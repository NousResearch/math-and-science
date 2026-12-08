import Lemmas.RelQuarticOwnerDrive
namespace F4Sp3Sp1InstantonComplex.RelQ
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
ownerBlocks ownersRest 1024 8036
theorem ownersAll : OwnerSpan 0 8036 := mergeOwner ownersFirst (mergeOwner ownersA ownersRest)
end F4Sp3Sp1InstantonComplex.RelQ
