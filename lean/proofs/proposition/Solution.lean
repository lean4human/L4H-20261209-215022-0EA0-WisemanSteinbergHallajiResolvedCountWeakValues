-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Quantum.ResolvedCountWeakValue

open D5.S3.Quantum.PassiveFockModel (Fock fockHilbert exponential onePhoton)

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-- The upstream Hilbert structure and distinguished vectors in the target's record. -/
private noncomputable def upstreamModes (k : ℕ) : ResolvedCountModes k where
  space :=
    { carrier := Fock k
      normed := (fockHilbert k).normed
      innerProduct := (fockHilbert k).innerProduct
      complete := (fockHilbert k).complete }
  exponential := exponential k
  onePhoton := onePhoton k

private theorem upstreamModes_eq (k : ℕ) : upstreamModes k = resolvedCountModes k := by
  induction k with
  | zero => with_unfolding_all rfl
  | succ k ih =>
      calc
        upstreamModes (k + 1) = resolvedCountModesStep (upstreamModes k) := by
          with_unfolding_all rfl
        _ = resolvedCountModesStep (resolvedCountModes k) :=
          congrArg (resolvedCountModesStep (k := k)) ih
        _ = resolvedCountModes (k + 1) := rfl

private theorem claimAt_upstream (k : ℕ) (ready : ResolvedCountPrepared (upstreamModes k)) :
    resolvedCountClaimAt (upstreamModes k) ready := by
  have allModes := D5.S3.Quantum.ResolvedCountWeakValue.result
  unfold D5.S3.Quantum.ResolvedCountWeakValue.claim at allModes
  have atMode := allModes k
  -- The extension maps and occupation formulas reduce to the upstream definitions.
  -- Density, number-domain and nonzero-probability witnesses are proof-irrelevant.
  with_unfolding_all exact atMode

theorem wishpool_solution : wishpool_target_prop := by
  intro k
  have transfer := claimAt_upstream k
  rw [upstreamModes_eq k] at transfer
  exact transfer (resolvedCountPrepared_canonical k)
