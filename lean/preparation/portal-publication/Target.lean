import Mathlib
/-!
The finite-mode model is adapted from TrureTuring at
0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5, in PassiveFockModel.lean,
BeamSplitter.lean and CompletedTensorSlaterGeometry.lean.
-/

open scoped BigOperators InnerProductSpace ENNReal NNReal ComplexOrder
open Filter Topology

/-- The one-particle mode amplitudes for a passive network. -/
abbrev ResolvedCountModesSpace (k : ℕ) := EuclideanSpace ℂ (Fin k)

abbrev ResolvedCountNetwork (k : ℕ) :=
  ResolvedCountModesSpace k ≃ₗᵢ[ℂ] ResolvedCountModesSpace k

/-- The carrier and instances used in one stage of the Fock recursion. -/
structure ResolvedCountHilbert where
  carrier : Type
  normed : NormedAddCommGroup carrier
  innerProduct : @InnerProductSpace ℂ carrier (inferInstance : RCLike ℂ)
    normed.toSeminormedAddCommGroup
  complete : @CompleteSpace carrier normed.toUniformSpace

instance resolvedCountHilbertNormed (H : ResolvedCountHilbert) :
    NormedAddCommGroup H.carrier := H.normed

instance resolvedCountHilbertInnerProduct (H : ResolvedCountHilbert) :
    InnerProductSpace ℂ H.carrier := H.innerProduct

instance resolvedCountHilbertComplete (H : ResolvedCountHilbert) :
    CompleteSpace H.carrier := H.complete

noncomputable abbrev resolvedCountHilbertStep (H : ResolvedCountHilbert) : ResolvedCountHilbert where
  carrier := lp (fun _ : ℕ => H.carrier) 2
  normed := inferInstance
  innerProduct := inferInstance
  complete := inferInstance

noncomputable def resolvedCountExponentialCoeff (α : ℂ) (n : ℕ) : ℂ := by
  exact α ^ n / (Real.sqrt (n.factorial : ℝ) : ℂ)

noncomputable def resolvedCountExponentialVector (α : ℂ) : (lp (fun _ : ℕ => ℂ) 2) := by
  have h_FockAttCoherentBridge_exponentialCoeff_norm_sq (α : ℂ) (n : ℕ) :
      ‖resolvedCountExponentialCoeff α n‖ ^ 2 = (‖α‖ ^ 2) ^ n / (n.factorial : ℝ) := by
    simp only [resolvedCountExponentialCoeff, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), div_pow,
      Real.sq_sqrt (Nat.cast_nonneg n.factorial), pow_right_comm ‖α‖ n 2]
  exact ⟨resolvedCountExponentialCoeff α, by
    apply memℓp_gen
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have hs := NormedSpace.expSeries_div_hasSum_exp (‖α‖ ^ 2)
    apply hs.summable.congr
    intro n
    exact (h_FockAttCoherentBridge_exponentialCoeff_norm_sq α n).symm⟩

noncomputable def resolvedCountTail {k : ℕ} (β : EuclideanSpace ℂ (Fin (k+1))) : EuclideanSpace ℂ (Fin k) := WithLp.toLp 2 (Fin.tail β)

private noncomputable def resolvedCountCons {k : ℕ} (a : ℂ) (β : EuclideanSpace ℂ (Fin k)) : EuclideanSpace ℂ (Fin (k+1)) :=
  WithLp.toLp 2 (Fin.cons a β)

noncomputable def resolvedCountHeadTensor {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (u : lp (fun _ : ℕ => ℂ) 2) (v : H) : lp (fun _ : ℕ => H) 2 :=
  lp.mapCLM 2 (fun _ : ℕ => (ContinuousLinearMap.id ℂ ℂ).smulRight v)
    (norm_nonneg ((ContinuousLinearMap.id ℂ ℂ).smulRight v)) (fun _ => le_rfl) u

lemma resolvedCountHeadTensor_inner {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u u' : lp (fun _ : ℕ => ℂ) 2) (v v' : H) :
    inner ℂ (resolvedCountHeadTensor u v) (resolvedCountHeadTensor u' v') = inner ℂ u u' * inner ℂ v v' := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum u u']
  simp only [resolvedCountHeadTensor, lp.mapCLM_apply_coe, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, inner_smul_left, inner_smul_right, RCLike.inner_apply]
  rw [← tsum_mul_right]
  apply tsum_congr
  intro n
  ring

/-- The completed Fock space together with its exponential and one-photon vectors. -/
structure ResolvedCountModes (k : ℕ) where
  space : ResolvedCountHilbert
  exponential : ResolvedCountModesSpace k → space.carrier
  onePhoton : ResolvedCountModesSpace k → space.carrier

/-- Add a mode by taking square-summable sequences indexed by its occupation. -/
@[reducible] noncomputable def resolvedCountModesStep {k : ℕ} (M : ResolvedCountModes k) :
    ResolvedCountModes (k + 1) where
  space := resolvedCountHilbertStep M.space
  exponential β :=
    resolvedCountHeadTensor (resolvedCountExponentialVector (β 0)) (M.exponential (resolvedCountTail β))
  onePhoton β :=
    lp.single 2 1 ((β 0) • M.exponential 0) + lp.single 2 0 (M.onePhoton (resolvedCountTail β))

@[reducible] noncomputable def resolvedCountModes : (k : ℕ) → ResolvedCountModes k
  | 0 => ⟨⟨ℂ, inferInstance, inferInstance, inferInstance⟩, fun _ => 1, fun _ => 0⟩
  | k + 1 => resolvedCountModesStep (resolvedCountModes k)

abbrev ResolvedCountFock (k : ℕ) := (resolvedCountModes k).space.carrier

noncomputable def resolvedCountExponential (k : ℕ) : ResolvedCountModesSpace k → ResolvedCountFock k :=
  (resolvedCountModes k).exponential

private theorem resolvedCountExponential_zero (β : ResolvedCountModesSpace 0) :
    resolvedCountExponential 0 β = 1 := rfl

private theorem resolvedCountExponential_succ {k : ℕ} (β : ResolvedCountModesSpace (k + 1)) :
    resolvedCountExponential (k + 1) β =
      resolvedCountHeadTensor (resolvedCountExponentialVector (β 0))
        (resolvedCountExponential k (resolvedCountTail β)) := rfl

noncomputable def resolvedCountCoherent (k : ℕ) (β : EuclideanSpace ℂ (Fin k)) : ResolvedCountFock k :=
  (Real.exp (-‖β‖ ^ 2 / 2) : ℂ) • resolvedCountExponential k β

lemma resolvedCountSingleCoeff_inner (α β : ℂ) (n : ℕ) :
    inner ℂ (resolvedCountExponentialCoeff α n) (resolvedCountExponentialCoeff β n) =
      ((starRingEnd ℂ) α * β) ^ n / (n.factorial : ℂ) := by
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hs : Real.sqrt (n.factorial : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity : 0 < (n.factorial : ℝ))).ne'
  have hsq : (Real.sqrt (n.factorial : ℝ) : ℂ) ^ 2 = (n.factorial : ℂ) := by
    norm_cast
    exact Real.sq_sqrt (Nat.cast_nonneg _)
  simp only [resolvedCountExponentialCoeff, RCLike.inner_apply, map_div₀, map_pow, Complex.conj_ofReal]
  rw [mul_pow]
  field_simp
  rw [hsq]
  ring

lemma resolvedCountSingleExponential_inner (α β : ℂ) :
    inner ℂ (resolvedCountExponentialVector α) (resolvedCountExponentialVector β) =
      Complex.exp ((starRingEnd ℂ) α * β) := by
  rw [lp.inner_eq_tsum]
  simp only [resolvedCountExponentialVector, resolvedCountSingleCoeff_inner]
  simpa only [Complex.exp_eq_exp_ℂ] using
    (NormedSpace.expSeries_div_hasSum_exp ((starRingEnd ℂ) α * β)).tsum_eq

lemma resolvedCountExponential_inner (k : ℕ) (β γ : EuclideanSpace ℂ (Fin k)) :
    inner ℂ (resolvedCountExponential k β) (resolvedCountExponential k γ) = Complex.exp (inner ℂ β γ) := by
  induction k with
  | zero => simp [resolvedCountExponential_zero, PiLp.inner_apply, RCLike.inner_apply]
  | succ k ih =>
    rw [resolvedCountExponential_succ, resolvedCountExponential_succ, resolvedCountHeadTensor_inner, resolvedCountSingleExponential_inner, ih,
      ← Complex.exp_add]
    congr 1
    simp [PiLp.inner_apply, Fin.sum_univ_succ, resolvedCountTail, Fin.tail, RCLike.inner_apply, mul_comm]

lemma resolvedCountExponential_total : ∀ k, ∀ v : ResolvedCountFock k,
    (∀ β, inner ℂ v (resolvedCountExponential k β) = 0) → v = 0 := by
  intro k
  induction k with
  | zero =>
    intro v hv
    have h := hv 0
    simpa [resolvedCountExponential_zero, RCLike.inner_apply] using h
  | succ k ih =>
    intro v hv
    let series (β : EuclideanSpace ℂ (Fin k)) : FormalMultilinearSeries ℂ ℂ ℂ :=
      FormalMultilinearSeries.ofScalars ℂ
        (fun n => inner ℂ (v n) (resolvedCountExponential k β) / (Real.sqrt (n.factorial : ℝ) : ℂ))
    have expansion (β : EuclideanSpace ℂ (Fin k)) :
        HasFPowerSeriesAt (fun z : ℂ => inner ℂ v (resolvedCountExponential (k+1) (resolvedCountCons z β)))
          (series β) 0 := by
      apply hasFPowerSeriesAt_iff.mpr
      filter_upwards [] with z
      simp only [zero_add]
      apply HasSum.congr_fun (lp.hasSum_inner v (resolvedCountExponential (k+1) (resolvedCountCons z β)))
      intro n
      simp only [series, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul,
        resolvedCountExponential_succ, resolvedCountHeadTensor, lp.mapCLM_apply_coe, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, resolvedCountCons, resolvedCountTail, Fin.tail_cons, Fin.cons_zero, Fin.cons_succ,
        WithLp.ofLp_toLp, inner_smul_right,
        resolvedCountExponentialVector,
        resolvedCountExponentialCoeff]
      ring
    apply lp.ext
    funext n
    apply ih
    intro β
    have hfun : (fun z : ℂ => inner ℂ v (resolvedCountExponential (k+1) (resolvedCountCons z β))) = 0 :=
      funext (fun z => hv _)
    have hs := expansion β
    rw [hfun] at hs
    have hc := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) hs.eq_zero
    simp only [series, FormalMultilinearSeries.coeff_ofScalars] at hc
    change inner ℂ (v n) (resolvedCountExponential k β) / (Real.sqrt (n.factorial : ℝ) : ℂ) = 0 at hc
    have hn : (Real.sqrt (n.factorial : ℝ) : ℂ) ≠ 0 := by
      norm_cast
      exact (Real.sqrt_pos.mpr (by positivity : 0 < (n.factorial : ℝ))).ne'
    exact (div_eq_zero_iff.mp hc).resolve_right hn

private lemma resolvedCountExponential_dense (k : ℕ) :
    DenseRange (Finsupp.linearCombination ℂ (resolvedCountExponential k)) := by
  have hspan : (Submodule.span ℂ (Set.range (resolvedCountExponential k))).topologicalClosure = ⊤ := by
    apply Submodule.topologicalClosure_eq_top_iff.mpr
    apply le_antisymm
    · intro v hv
      have hz : v = 0 := resolvedCountExponential_total k v (fun β => by
        have hm : resolvedCountExponential k β ∈ Submodule.span ℂ (Set.range (resolvedCountExponential k)) :=
          Submodule.subset_span ⟨β, rfl⟩
        exact Submodule.inner_left_of_mem_orthogonal hm hv)
      simp [hz]
    · exact bot_le
  rw [← Finsupp.range_linearCombination] at hspan
  change Dense (Set.range (Finsupp.linearCombination ℂ (resolvedCountExponential k)))
  rw [dense_iff_closure_eq]
  simpa only [Submodule.topologicalClosure_coe, Submodule.top_coe, LinearMap.coe_range] using
    congrArg (fun K : Submodule ℂ (ResolvedCountFock k) => (K : Set (ResolvedCountFock k))) hspan

private lemma resolvedCountPassiveExponential_dense {k : ℕ} (V : (EuclideanSpace ℂ (Fin k) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin k))) :
    DenseRange (Finsupp.linearCombination ℂ (resolvedCountExponential k ∘ V)) := by
  have heq : Set.range (resolvedCountExponential k ∘ V) = Set.range (resolvedCountExponential k) := by
    exact EquivLike.range_comp (resolvedCountExponential k) V
  have hr := Finsupp.range_linearCombination (R := ℂ) (v := resolvedCountExponential k ∘ V)
  have hb := Finsupp.range_linearCombination (R := ℂ) (v := resolvedCountExponential k)
  have heq' : Set.range (Finsupp.linearCombination ℂ (resolvedCountExponential k ∘ V)) =
      Set.range (Finsupp.linearCombination ℂ (resolvedCountExponential k)) :=
    congrArg (fun K : Submodule ℂ (ResolvedCountFock k) => (K : Set (ResolvedCountFock k)))
      (hr.trans ((congrArg (Submodule.span ℂ) heq).trans hb.symm))
  change Dense (Set.range (Finsupp.linearCombination ℂ (resolvedCountExponential k ∘ V)))
  rw [heq']
  exact resolvedCountExponential_dense k

private lemma resolvedCountPassiveSpan_norm {k : ℕ} (V : (EuclideanSpace ℂ (Fin k) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin k))) (c : EuclideanSpace ℂ (Fin k) →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ (resolvedCountExponential k ∘ V) c‖ =
      ‖Finsupp.linearCombination ℂ (resolvedCountExponential k) c‖ := by
  classical
  have hg (β γ : EuclideanSpace ℂ (Fin k)) :
      inner ℂ (resolvedCountExponential k (V β)) (resolvedCountExponential k (V γ)) =
        inner ℂ (resolvedCountExponential k β) (resolvedCountExponential k γ) := by
    simp only [resolvedCountExponential_inner, V.inner_map_map]
  have hs : inner ℂ (Finsupp.linearCombination ℂ (resolvedCountExponential k ∘ V) c)
      (Finsupp.linearCombination ℂ (resolvedCountExponential k ∘ V) c) =
      inner ℂ (Finsupp.linearCombination ℂ (resolvedCountExponential k) c)
        (Finsupp.linearCombination ℂ (resolvedCountExponential k) c) := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, Function.comp_def, hg]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hs
  have hsq : ‖Finsupp.linearCombination ℂ (resolvedCountExponential k ∘ V) c‖ ^ 2 =
      ‖Finsupp.linearCombination ℂ (resolvedCountExponential k) c‖ ^ 2 := by exact_mod_cast hs
  nlinarith [norm_nonneg (Finsupp.linearCombination ℂ (resolvedCountExponential k ∘ V) c),
    norm_nonneg (Finsupp.linearCombination ℂ (resolvedCountExponential k) c)]

/-- Density and norm preservation needed for the continuous extension. -/
structure ResolvedCountEvolutionReady {k : ℕ} (M : ResolvedCountModes k) : Prop where
  dense : DenseRange (Finsupp.linearCombination ℂ M.exponential)
  imageDense : ∀ V : ResolvedCountNetwork k,
    DenseRange (Finsupp.linearCombination ℂ (M.exponential ∘ V))
  normEq : ∀ (V : ResolvedCountNetwork k) (c : ResolvedCountModesSpace k →₀ ℂ),
    ‖Finsupp.linearCombination ℂ (M.exponential ∘ V) c‖ =
      ‖Finsupp.linearCombination ℂ M.exponential c‖

noncomputable def resolvedCountGamma {k : ℕ} (M : ResolvedCountModes k)
    (h : ResolvedCountEvolutionReady M) (V : ResolvedCountNetwork k) :
    M.space.carrier ≃ₗᵢ[ℂ] M.space.carrier :=
  (LinearEquiv.refl ℂ (ResolvedCountModesSpace k →₀ ℂ)).extendOfIsometry
    (Finsupp.linearCombination ℂ M.exponential)
    (Finsupp.linearCombination ℂ (M.exponential ∘ V))
    h.dense (h.imageDense V) (h.normEq V)

private theorem resolvedCountEvolutionReady_canonical (k : ℕ) :
    ResolvedCountEvolutionReady (resolvedCountModes k) :=
  ⟨resolvedCountExponential_dense k, resolvedCountPassiveExponential_dense,
    resolvedCountPassiveSpan_norm⟩

noncomputable def resolvedCountCanonicalGamma {k : ℕ} (V : ResolvedCountNetwork k) :
    ResolvedCountFock k ≃ₗᵢ[ℂ] ResolvedCountFock k :=
  resolvedCountGamma (resolvedCountModes k) (resolvedCountEvolutionReady_canonical k) V

lemma resolvedCountCanonicalGamma_exponential {k : ℕ} (V : (EuclideanSpace ℂ (Fin k) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin k))) (β : EuclideanSpace ℂ (Fin k)) :
    resolvedCountCanonicalGamma V (resolvedCountExponential k β) = resolvedCountExponential k (V β) := by
  have h := LinearEquiv.extendOfIsometry_eq
    (LinearEquiv.refl ℂ (EuclideanSpace ℂ (Fin k) →₀ ℂ))
    (Finsupp.linearCombination ℂ (resolvedCountExponential k))
    (Finsupp.linearCombination ℂ (resolvedCountExponential k ∘ V))
    (resolvedCountExponential_dense k) (resolvedCountPassiveExponential_dense V) (resolvedCountPassiveSpan_norm V)
    (Finsupp.single β 1)
  simpa [resolvedCountCanonicalGamma, resolvedCountGamma, resolvedCountExponential] using h

lemma resolvedCountCanonicalGamma_coherent {k : ℕ} (V : (EuclideanSpace ℂ (Fin k) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin k))) (β : EuclideanSpace ℂ (Fin k)) :
    resolvedCountCanonicalGamma V (resolvedCountCoherent k β) = resolvedCountCoherent k (V β) := by
  simp only [resolvedCountCoherent, map_smul, resolvedCountCanonicalGamma_exponential, V.norm_map]

noncomputable def ResolvedCountNumberDomain {k : ℕ} (ψ : ResolvedCountFock (k+1)) : Prop :=
  Memℓp (fun n : ℕ => (n : ℂ) • ψ n) 2

private lemma resolvedCountNumberExponential_mem (α : ℂ) :
    Memℓp (fun n : ℕ => (n : ℂ) *
      resolvedCountExponentialCoeff α n) 2 := by
  apply (lp.memℓp
    (resolvedCountExponentialVector (2*α))).mono'
  intro n
  change ‖(n : ℂ) *
    resolvedCountExponentialCoeff α n‖ ≤
    ‖resolvedCountExponentialCoeff (2*α) n‖
  simp only [resolvedCountExponentialCoeff,
    norm_mul, norm_div, norm_natCast, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_ofNat, mul_pow]
  rw [← mul_div_assoc]
  gcongr
  exact_mod_cast (Nat.le_of_lt n.lt_two_pow_self)

noncomputable def resolvedCountNumberExponential (α : ℂ) : lp (fun _ : ℕ => ℂ) 2 :=
  ⟨_, resolvedCountNumberExponential_mem α⟩

private lemma resolvedCountCoherent_numberDomain {k : ℕ} (β : EuclideanSpace ℂ (Fin (k+1))) : ResolvedCountNumberDomain (resolvedCountCoherent (k+1) β) := by
  let ψ : ResolvedCountFock (k+1) := (Real.exp (-‖β‖ ^ 2 / 2) : ℂ) •
    resolvedCountHeadTensor (resolvedCountNumberExponential (β 0)) (resolvedCountExponential k (resolvedCountTail β))
  have he : (fun n : ℕ => (n : ℂ) • resolvedCountCoherent (k+1) β n) = ψ := by
    funext n
    change (n : ℂ) • ((Real.exp (-‖β‖ ^ 2 / 2) : ℂ) •
      (resolvedCountExponentialCoeff (β 0) n •
        resolvedCountExponential k (resolvedCountTail β))) =
      (Real.exp (-‖β‖ ^ 2 / 2) : ℂ) •
        (((n : ℂ) * resolvedCountExponentialCoeff
          (β 0) n) • resolvedCountExponential k (resolvedCountTail β))
    simp only [smul_smul]
    congr 1
    ring
  unfold ResolvedCountNumberDomain
  rw [he]
  exact lp.memℓp ψ

noncomputable def resolvedCountVacuum (k : ℕ) : ResolvedCountFock k :=
  resolvedCountExponential k 0

noncomputable def resolvedCountOnePhoton (k : ℕ) : ResolvedCountModesSpace k → ResolvedCountFock k :=
  (resolvedCountModes k).onePhoton

private theorem resolvedCountOnePhoton_zero (β : ResolvedCountModesSpace 0) :
    resolvedCountOnePhoton 0 β = 0 := rfl

lemma resolvedCountVacuum_exponential_inner (k : ℕ) (β : EuclideanSpace ℂ (Fin k)) :
    inner ℂ (resolvedCountVacuum k) (resolvedCountExponential k β) = 1 := by
  simp [resolvedCountVacuum, resolvedCountExponential_inner]

lemma resolvedCountOnePhoton_exponential_inner (k : ℕ) (β γ : EuclideanSpace ℂ (Fin k)) :
    inner ℂ (resolvedCountOnePhoton k β) (resolvedCountExponential k γ) = inner ℂ β γ := by
  induction k with
  | zero => simp [resolvedCountOnePhoton_zero, PiLp.inner_apply]
  | succ k ih =>
    change inner ℂ (lp.single 2 1 ((β 0) • resolvedCountVacuum k) +
      lp.single 2 0 (resolvedCountOnePhoton k (resolvedCountTail β)))
      (resolvedCountHeadTensor (resolvedCountExponentialVector (γ 0))
        (resolvedCountExponential k (resolvedCountTail γ))) = _
    rw [inner_add_left, lp.inner_single_left, lp.inner_single_left]
    simp only [resolvedCountHeadTensor, lp.mapCLM_apply_coe, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, inner_smul_left, inner_smul_right,
      resolvedCountExponentialVector,
      resolvedCountExponentialCoeff,
      pow_one, pow_zero, Nat.factorial_one, Nat.factorial_zero, Nat.cast_one,
      Real.sqrt_one, Complex.ofReal_one, div_one, one_mul,
      resolvedCountVacuum_exponential_inner, mul_one, ih]
    simp [PiLp.inner_apply, Fin.sum_univ_succ, resolvedCountTail, Fin.tail, RCLike.inner_apply, mul_comm]

lemma resolvedCountCanonicalGamma_onePhoton {k : ℕ} (V : (EuclideanSpace ℂ (Fin k) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin k))) (β : EuclideanSpace ℂ (Fin k)) :
    resolvedCountCanonicalGamma V (resolvedCountOnePhoton k β) = resolvedCountOnePhoton k (V β) := by
  apply sub_eq_zero.mp
  apply resolvedCountExponential_total k
  intro γ
  rw [inner_sub_left]
  have ht : resolvedCountExponential k γ = resolvedCountCanonicalGamma V (resolvedCountExponential k (V.symm γ)) := by
    simp [resolvedCountCanonicalGamma_exponential]
  rw [ht, (resolvedCountCanonicalGamma V).inner_map_map, resolvedCountCanonicalGamma_exponential,
    resolvedCountOnePhoton_exponential_inner, resolvedCountOnePhoton_exponential_inner]
  have hv := V.inner_map_map β (V.symm γ)
  exact sub_eq_zero.mpr (by simpa using hv.symm)

private lemma resolvedCountOnePhoton_apply {k : ℕ} (β : EuclideanSpace ℂ (Fin (k+1))) (n : ℕ) :
    resolvedCountOnePhoton (k+1) β n = (if n = 1 then (β 0) • resolvedCountVacuum k else 0) +
      (if n = 0 then resolvedCountOnePhoton k (resolvedCountTail β) else 0) := by
  change (lp.single 2 1 ((β 0) • resolvedCountVacuum k) : lp (fun _ : ℕ => ResolvedCountFock k) 2) n +
    (lp.single 2 0 (resolvedCountOnePhoton k (resolvedCountTail β)) : lp (fun _ : ℕ => ResolvedCountFock k) 2) n = _
  by_cases h1 : n = 1 <;> by_cases h0 : n = 0 <;>
    simp [lp.single_apply, Pi.single_apply, h1, h0]

private lemma resolvedCountOnePhoton_numberDomain {k : ℕ} (β : EuclideanSpace ℂ (Fin (k+1))) :
    ResolvedCountNumberDomain (resolvedCountOnePhoton (k+1) β) := by
  have he : (fun n : ℕ => (n : ℂ) • resolvedCountOnePhoton (k+1) β n) =
      (lp.single 2 1 ((β 0) • resolvedCountVacuum k) : lp (fun _ : ℕ => ResolvedCountFock k) 2) := by
    funext n
    by_cases h1 : n = 1
    · subst n; simp [resolvedCountOnePhoton_apply, lp.single_apply, Pi.single_apply]
    · by_cases h0 : n = 0
      · subst n; simp [resolvedCountOnePhoton_apply, lp.single_apply, Pi.single_apply]
      · simp [resolvedCountOnePhoton_apply, lp.single_apply, Pi.single_apply, h1, h0]
  unfold ResolvedCountNumberDomain
  rw [he]
  exact lp.memℓp _

noncomputable def resolvedCountCoherentInput {k : ℕ} (M : ResolvedCountModes (k + 1))
    (α : ℂ) : M.space.carrier :=
  let β := EuclideanSpace.single (0 : Fin (k + 1)) α
  (Real.exp (-‖β‖ ^ 2 / 2) : ℂ) • M.exponential β

noncomputable def resolvedCountSingleInput {k : ℕ} (M : ResolvedCountModes (k + 1)) :
    M.space.carrier :=
  M.onePhoton (EuclideanSpace.single (0 : Fin (k + 1)) 1)

/-- The model supplies the passive extension and the domain of the number insertion. -/
structure ResolvedCountPrepared {k : ℕ} (M : ResolvedCountModes k) : Prop where
  evolution : ResolvedCountEvolutionReady (resolvedCountModesStep M)
  coherentDomain : ∀ (A : ResolvedCountNetwork (k + 1)) (α : ℂ),
    Memℓp (fun n : ℕ => (n : ℂ) •
      (resolvedCountGamma (resolvedCountModesStep M) evolution A
        (resolvedCountCoherentInput (resolvedCountModesStep M) α)) n) 2
  singleDomain : ∀ (A : ResolvedCountNetwork (k + 1)),
    Memℓp (fun n : ℕ => (n : ℂ) •
      (resolvedCountGamma (resolvedCountModesStep M) evolution A
        (resolvedCountSingleInput (resolvedCountModesStep M))) n) 2

theorem resolvedCountPrepared_canonical (k : ℕ) :
    ResolvedCountPrepared (resolvedCountModes k) := by
  refine ⟨resolvedCountEvolutionReady_canonical (k + 1), ?_, ?_⟩
  · intro A α
    change ResolvedCountNumberDomain (resolvedCountCanonicalGamma A
      (resolvedCountCoherent (k + 1) (EuclideanSpace.single (0 : Fin (k + 1)) α)))
    rw [resolvedCountCanonicalGamma_coherent]
    exact resolvedCountCoherent_numberDomain _
  · intro A
    change ResolvedCountNumberDomain (resolvedCountCanonicalGamma A
      (resolvedCountOnePhoton (k + 1) (EuclideanSpace.single (0 : Fin (k + 1)) 1)))
    rw [resolvedCountCanonicalGamma_onePhoton]
    exact resolvedCountOnePhoton_numberDomain _

/-- Project onto a fixed occupation of the first mode, retaining all other modes. -/
noncomputable def resolvedCountProjector {k : ℕ} (M : ResolvedCountModes k) (m : ℕ) :
    (resolvedCountModesStep M).space.carrier →L[ℂ] (resolvedCountModesStep M).space.carrier :=
  (lp.singleContinuousLinearMap ℂ (fun _ : ℕ => M.space.carrier) 2 m).comp
    (lp.evalCLM ℂ (fun _ : ℕ => M.space.carrier) 2 m)

noncomputable def resolvedCountProbability {k : ℕ} (M : ResolvedCountModes k)
    (m : ℕ) (ψ : (resolvedCountModesStep M).space.carrier) : ℝ :=
  ‖ψ m‖ ^ 2

/-- Equation (2), using the final vector and the evolved number-inserted vector. -/
noncomputable def resolvedCountWeakValue {k : ℕ} (M : ResolvedCountModes k)
    (m : ℕ) (ψ inserted : (resolvedCountModesStep M).space.carrier)
    (_h : resolvedCountProbability M m ψ ≠ 0) : ℂ :=
  inner ℂ ψ (resolvedCountProjector M m inserted) / inner ℂ ψ (resolvedCountProjector M m ψ)

/-- The resolved-count identity in a network with k + 1 modes. -/
def resolvedCountClaimAt {k : ℕ} (M : ResolvedCountModes k)
    (h : ResolvedCountPrepared M) : Prop :=
  ∀ (A B : ResolvedCountNetwork (k + 1)) (α : ℂ), α ≠ 0 →
    let N := resolvedCountModesStep M
    let evolveA := resolvedCountGamma N h.evolution A
    let evolveB := resolvedCountGamma N h.evolution B
    let coherentProbe := evolveA (resolvedCountCoherentInput N α)
    let singleProbe := evolveA (resolvedCountSingleInput N)
    let coherentFinal := evolveB coherentProbe
    let singleFinal := evolveB singleProbe
    let coherentInserted := evolveB ⟨fun n : ℕ => (n : ℂ) • coherentProbe n, h.coherentDomain A α⟩
    let singleInserted := evolveB ⟨fun n : ℕ => (n : ℂ) • singleProbe n, h.singleDomain A⟩
    ∀ (m : ℕ) (hm : resolvedCountProbability M m coherentFinal ≠ 0),
      ∃ h0 : resolvedCountProbability M 0 coherentFinal ≠ 0,
        if m = 0 then
          resolvedCountWeakValue M m coherentFinal coherentInserted hm -
            resolvedCountWeakValue M 0 coherentFinal coherentInserted h0 = 0
        else
          ∃ h1 : resolvedCountProbability M 1 singleFinal ≠ 0,
            resolvedCountWeakValue M m coherentFinal coherentInserted hm -
              resolvedCountWeakValue M 0 coherentFinal coherentInserted h0 =
              (m : ℂ) * resolvedCountWeakValue M 1 singleFinal singleInserted h1

/-- Wiseman, Steinberg and Hallaji, arXiv:2211.15761v2, V, p. 6. -/
def wishpool_target_prop : Prop :=
  ∀ k : ℕ, resolvedCountClaimAt (resolvedCountModes k) (resolvedCountPrepared_canonical k)
