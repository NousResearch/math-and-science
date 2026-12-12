"""Optional independent replay using Lean, nauty geng, and python-igraph."""
import argparse
import ast
from collections import Counter
from hashlib import sha256
from pathlib import Path
import subprocess
import tempfile

import igraph
from check_order12 import PAIR, from_edges, ico_edge

PIN = "0cd09ee741e400dbb8fa2f08b53485259d3eca32"
CHALLENGE = "spectral_turan_icosahedron/lean/Challenge.lean"
DIGEST = "1c07e7ffd78efaefef780a4f0768ca7e53a76375d47f0d52465323ffc29217bd"


def check(ok, message):
    if not ok:
        raise ValueError(message)


def frozen_graph(repo, lean):
    data = subprocess.check_output(["git", "-C", str(repo), "show", f"{PIN}:{CHALLENGE}"])
    check(sha256(data).hexdigest() == DIGEST, "unexpected challenge digest")
    definition = "def icosaAdj " + data.decode().split("def icosaAdj ")[1].split("\n\n")[0]
    evaluate = """#eval (List.finRange 12).map (fun u => (List.finRange 12).foldl
  (fun n v => n + (if icosaAdj u v then 2^v.val else 0)) (0 : Nat))"""
    with tempfile.TemporaryDirectory() as temp:
        script = Path(temp)/"Frozen.lean"
        script.write_text("import Std\n"+definition+"\n"+evaluate+"\n")
        out = subprocess.check_output([lean, str(script)], cwd=repo/Path(CHALLENGE).parent, text=True)
    masks = tuple(ast.literal_eval(out))
    check(masks == from_edges((i,j) for i,j in PAIR if ico_edge(i,j)), "frozen adjacency differs")
    named = igraph.Graph.Famous("Icosahedron")
    source = igraph.Graph(12, [(i,j) for i,j in PAIR if masks[i] & (1<<j)])
    check(named.isomorphic_vf2(source), "independent named graph differs")
    return named.complementer(loops=False)


def graphs(geng, n, end):
    pairs = [(u,v) for v in range(n) for u in range(v)]
    with subprocess.Popen([geng, "-q", str(n), f"0:{end}"], stdout=subprocess.PIPE) as gen:
        for line in gen.stdout:
            raw = line.rstrip(b"\n")
            check(raw[0] == n+63 and len(raw)==1+(len(pairs)+5)//6, "invalid graph6 row")
            bits = [x-63 for x in raw[1:]]
            yield igraph.Graph(n,[e for i,e in enumerate(pairs) if bits[i//6] & (1<<(5-i%6))])
        check(gen.wait()==0, "geng failed")


def active(graph):
    return graph.induced_subgraph([i for i,d in enumerate(graph.degree()) if d])


def positive_definite(host):
    """Fraction-free elimination yields all leading principal determinants."""
    adj = host.get_adjacency().data
    n = len(adj)
    a = [[203*(i==j)-20*adj[i][j] for j in range(n)] for i in range(n)]
    prior = 1
    for k in range(n):
        pivot = a[k][k]
        if pivot <= 0:
            return False
        for i in range(k+1,n):
            for j in range(k+1,n):
                a[i][j], rem = divmod(a[i][j]*pivot-a[i][k]*a[k][j], prior)
                check(rem == 0, "nonexact Bareiss division")
        prior = pivot
    return True


def below13(graph):
    adj = graph.get_adjlist()
    x = [1]*13
    for _ in range(16):
        total = sum(x)
        y = [total-x[i]-sum(x[j] for j in neighbors) for i,neighbors in enumerate(adj)]
        if all(2500*v < 26821*w for v,w in zip(y,x)):
            return True
        if min(y)==0 or all(2500*v >= 26821*w for v,w in zip(y,x)):
            break
        x = y
    return False


def run(repo, lean, geng):
    allowed = frozen_graph(repo, lean)
    totals = Counter()
    for g in graphs(geng,12,8):
        totals["all12"] += 1
        h = active(g)
        if allowed.subisomorphic_vf2(h):
            continue
        if h.clique_number()>=4:
            totals["missingK4"] += 1
        else:
            check(positive_definite(g.complementer(loops=False)), "order-12 bound failed")
            totals["pd12"] += 1
    for g in graphs(geng,13,14):
        totals["all13"] += 1
        if below13(g):
            totals["bounded13"] += 1
            continue
        if g.clique_number()>=5:
            check(g.ecount()==10, "additional order-13 equality candidate")
            totals["winner13"] += 1
            continue
        for v in sorted(range(13),key=g.degree,reverse=True):
            h=g.copy()
            h.delete_vertices(v)
            if allowed.subisomorphic_vf2(active(h)):
                totals["embeds13"] += 1
                break
        else:
            raise ValueError("unresolved order-13 graph")
    check(totals == {"all12":774, "missingK4":10, "pd12":10, "all13":738997,
                     "bounded13":737371, "winner13":1, "embeds13":1625},
          f"unexpected independent counts: {totals}")
    print(dict(totals))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--geng", default="geng")
    args = parser.parse_args()
    run(args.repo.resolve(), args.lean, args.geng)
