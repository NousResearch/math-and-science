"""Compare two uncompressed Lean 4 export streams with one changed name segment.

Usage: python3 verify_export_rename.py OLD_ARCHIVE.tar.zst NEW_STREAM.ndjson.zst
The archive must contain part1-main/solution.ndjson. The zstd CLI must be on PATH.
"""
import argparse
import hashlib
import itertools
import json
import subprocess
import tarfile
from collections import Counter


def occurrences(node, needle, path=()):
    if isinstance(node, dict):
        for key, value in node.items():
            yield from occurrences(value, needle, path + (key,))
    elif isinstance(node, list):
        for value in node:
            yield from occurrences(value, needle, path + ('[]',))
    elif type(node) is int and node == needle:
        yield '.'.join(path)


def compare(old_stream, new_stream):
    old_digest = hashlib.sha256()
    new_digest = hashlib.sha256()
    names = ['']
    new_names = {}
    changed_lines = []
    counts = Counter()
    declarations = []
    size = 0
    token = None

    for number, (old_line, new_line) in enumerate(itertools.zip_longest(old_stream, new_stream), 1):
        if old_line is None or new_line is None or len(old_line) != len(new_line):
            raise ValueError('Streams have different line counts or lengths')
        old_digest.update(old_line)
        new_digest.update(new_line)
        if old_line != new_line:
            old = json.loads(old_line)
            new = json.loads(new_line)
            if list(old) != ['in', 'str'] or list(new) != ['in', 'str']:
                raise ValueError('Difference outside a name record')
            if changed_lines or old['in'] != new['in'] or old['str']['pre'] != new['str']['pre']:
                raise ValueError('Difference outside one segment of one name')
            offsets = [size + p for p,(a,b) in enumerate(zip(old_line,new_line)) if a != b]
            changed_lines.append({'line': number, 'byte_offsets_zero_based': offsets})
            token = str(old['in']).encode()
            changed_index = old['in']
        if b'"in":' in old_line:
            rec = json.loads(old_line)
            i = rec['in']
            if i != len(names):
                raise ValueError('Malformed name index')
            item = rec.get('str') or rec['num']
            p = item['pre']
            segment = str(item['str'] if 'str' in item else item['i'])
            prefix = names[p]
            name = prefix + '.' + segment if prefix else segment
            names.append(name)
            if old_line != new_line:
                new_segment = new['str']['str']
                new_names[i] = prefix + '.' + new_segment if prefix else new_segment
            elif p in new_names:
                new_names[i] = new_names[p] + '.' + segment
        elif token and token in old_line:
            obj = json.loads(old_line)
            for field in occurrences(obj, changed_index):
                counts[field] += 1
                if field in ('thm.name', 'def.name', 'axiom.name', 'opaque.name'):
                    declaration = obj[field.split('.')[0]]
                    declarations.append({'kind': field.split('.')[0], 'type': declaration['type'],
                                         'value': declaration.get('value'), 'line': number})
        size += len(old_line)
    if len(changed_lines) != 1 or len(changed_lines[0]['byte_offsets_zero_based']) != 1:
        raise ValueError('Expected precisely one byte to change')
    if len(new_names) != 1 or len(declarations) != 1:
        raise ValueError('Expected one renamed declaration without descendant names')
    if new_names[changed_index] in names or names.count(names[changed_index]) != 1:
        raise ValueError('Rename overlaps another interned name')
    return {'bytes_per_export':size,'lines_per_export':number,'old_sha256':old_digest.hexdigest(),
            'new_sha256':new_digest.hexdigest(),'difference':changed_lines[0],
            'interned_name_index':changed_index,'old_name':names[changed_index],
            'new_name':new_names[changed_index], 'renamed_descendants':0,
            'old_name_unique':True,'new_name_absent_from_old_table':True,
            'declaration':declarations[0], 'occurrences_of_index_after_interning_outside_name_table':dict(sorted(counts.items()))}


def compare_compressed(old_path, new_path):
    with subprocess.Popen(['zstd', '-q', '-dc', old_path], stdout=subprocess.PIPE) as old, \
         subprocess.Popen(['zstd', '-q', '-dc', new_path], stdout=subprocess.PIPE) as new:
        result = None
        with tarfile.open(fileobj=old.stdout, mode='r|', bufsize=2**20) as archive:
            for member in archive:
                if member.name != 'part1-main/solution.ndjson':
                    continue
                if result is not None:
                    raise ValueError('Duplicate solution member')
                result = compare(archive.extractfile(member), new.stdout)
        while old.stdout.read(2**20):
            pass
        if old.wait() or new.wait() or result is None:
            raise ValueError('Incomplete compressed input')
        return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('old_archive')
    parser.add_argument('new_stream')
    args = parser.parse_args()
    print(json.dumps(compare_compressed(args.old_archive, args.new_stream), indent=2))
