module
public import GalesNimThresholdBoundaryCode
public import GalesNimThresholdBoundaryFinite

@[expose] public section
namespace GalesNim.Threshold.Boundary

def guessE : Nat → Nat → List Nat → Nat :=
  slotGuess 37 101 16
    0x2000000050000000000020001000000020002000000000000000000000001000100000000000100010000000000020000000000000000000000000000000000000000000600000000
    0xaaaa00000000a5a5a0a01a1a0000000000004a4a000000006a6a0000000000000000aaaa000000005a5aa0a04a4aaaaa00004a4a00005a5aaaaaaaaaaaaa1a1aa0a01a1aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000a5a5aaaa00004a4aaaaaa0a000000000aaaa0000000000000000aaaa000000000a0aa5a5000000000000a5a51a1a000000000000000000000000aaaaa5a5aaaaa5a50a0aa5a51a1aaaaaa5a5aaaa0000aaaaaaaaaaaa00000a0aaaaa00000000a0a0aaaaaaaaaaaaaaaaaaaa00005a5aa0a0

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem gridE : (boxes [4,5,7]).all (lowGrid guessE 5) = true := by
  decide +kernel

theorem sampleE : guessE 1 0 [4,5,7] = 2 ∧ guessE 3 0 [4,5,7] = 2 := by
  decide +kernel

#print axioms gridE
#print axioms sampleE
end GalesNim.Threshold.Boundary
