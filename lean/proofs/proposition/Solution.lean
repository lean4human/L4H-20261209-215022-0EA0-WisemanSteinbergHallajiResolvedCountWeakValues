-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Quantum.ResolvedCountWeakValue

/-- The upstream Hilbert structure and distinguished vectors in the target's record. -/
private noncomputable def resolvedCountUpstreamModes (k : ℕ) : ResolvedCountModes k where
  space :=
    { carrier := D5.S3.Quantum.PassiveFockModel.Fock k
      normed := (D5.S3.Quantum.PassiveFockModel.fockHilbert k).normed
      innerProduct := (D5.S3.Quantum.PassiveFockModel.fockHilbert k).innerProduct
      complete := (D5.S3.Quantum.PassiveFockModel.fockHilbert k).complete }
  exponential := D5.S3.Quantum.PassiveFockModel.exponential k
  onePhoton := D5.S3.Quantum.PassiveFockModel.onePhoton k

private theorem resolvedCountUpstreamModes_zero :
    resolvedCountUpstreamModes 0 = resolvedCountModes 0 := by
  with_unfolding_all rfl

private theorem resolvedCountUpstreamModes_succ (k : ℕ) :
    resolvedCountUpstreamModes (k + 1) = resolvedCountModesStep (resolvedCountUpstreamModes k) := by
  with_unfolding_all rfl

private theorem resolvedCountUpstreamModes_eq (k : ℕ) :
    resolvedCountUpstreamModes k = resolvedCountModes k := by
  induction k with
  | zero => exact resolvedCountUpstreamModes_zero
  | succ k ih =>
      calc
        resolvedCountUpstreamModes (k + 1) = resolvedCountModesStep (resolvedCountUpstreamModes k) :=
          resolvedCountUpstreamModes_succ k
        _ = resolvedCountModesStep (resolvedCountModes k) :=
          congrArg (resolvedCountModesStep (k := k)) ih
        _ = resolvedCountModes (k + 1) := rfl

private theorem resolvedCountClaimAt_upstream (k : ℕ)
    (ready : ResolvedCountPrepared (resolvedCountUpstreamModes k)) :
    resolvedCountClaimAt (resolvedCountUpstreamModes k) ready := by
  have allModes := D5.S3.Quantum.ResolvedCountWeakValue.result
  unfold D5.S3.Quantum.ResolvedCountWeakValue.claim at allModes
  have atMode := allModes k
  unfold resolvedCountClaimAt
  intro A B α hα
  dsimp only
  intro m hm
  -- The extension maps and occupation formulas reduce to the upstream definitions.
  -- The density, number-domain and nonzero-probability witnesses are proof-irrelevant.
  with_unfolding_all
    have atCount := atMode A B α hα m hm
    obtain ⟨h0, hValue⟩ := atCount
    refine ⟨?_, ?_⟩
    · exact h0
    · exact hValue

theorem wishpool_solution : wishpool_target_prop := by
  intro k
  have transfer := resolvedCountClaimAt_upstream k
  rw [resolvedCountUpstreamModes_eq k] at transfer
  exact transfer (resolvedCountPrepared_canonical k)
