-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneInputPhase
public import TiltedIsing.Impl.Reference.PlaneFlavourNeutral
import all TiltedIsing.Impl.Reference.NativeCoefficientPlateau
import TiltedIsing.Impl.Reference.GMT17PureLocalShellSmooth
import TiltedIsing.Impl.RG.JetKernelLowSymbolInterior
import all TiltedIsing.Impl.RG.CoefficientRgReferenceWickAliasConservation

/-! # The strict ordinary band of a depth-`j` scalar matching

The analogue at depth `j` of `routeB_routedOrdinarySeed_mem_band`: the routed-line
multipliers of the shell `j` at the native ratio `nativeStepRatio D g j` vanish outside the
band `momentumNorm (D.A _) < 2 * infraredScale D.shell j`. -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The shell-`j` radial cutoff of a point at distance at least `c0 / 2^j` vanishes. -/
theorem routeB_irShell_eq_zero_of_le_depth (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0)
    (j : ℕ) {q : ℝ × ℝ} (hq : c0 ≤ (2 : ℝ)^j * planeNorm q) :
    P.irShell c0 j q = 0 := by
  unfold GMT20Parameters.irShell GMT20Parameters.irCutoff GMT20Parameters.irProfile
  have h1 : 2 ≤ 2 * ((2 : ℝ) ^ j * planeNorm q) / c0 := by
    rw [le_div_iff₀ hc]; linarith
  have h2 : 2 ≤ 2 * ((2 : ℝ) ^ (j + 1) * planeNorm q) / c0 := by
    rw [le_div_iff₀ hc, pow_succ]
    have := planeNorm_nonneg q
    have h3 : (0:ℝ) ≤ (2:ℝ)^j * planeNorm q := by positivity
    nlinarith
  rw [P.chi.eq_zero _ h1, P.chi.eq_zero _ h2, sub_self]

/-- For a neutral ordinary vertex of a scalar matching at depth `j`, the actual routed
field momenta give a conserving lattice word in the strict shell-`j` band. -/
theorem routeB_routedOrdinarySeed_mem_band_depth
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) {r q m : ℕ} {f src : Fin (r+1) → ℕ}
    (pick : Fin q ⊕ (Fin q ⊕ Fin 0) ≃ Σ i, Fin (f i))
    (slot : Fin m → Σ i, Fin (src i)) (σ : Equiv.Perm (Fin q))
    (p : Fin q → ReferenceSamplingPlane) (κ : Fin 0 ⊕ Fin m → ReferenceSamplingPlane)
    (χ : Fin q → Bool) (v : Fin (r+1)) (hsrc : src v = 0)
    (a : Fin (f v) → Bool × Bool) (ha : PlaneFlavourNeutral D a)
    (hline : (∏ e, (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) j
      (nativeStepRatio D g j) (if χ (σ e) then 1 else -1)
      ((packet7C3Parameters D).chartInv (referenceWickAngularMomentum (p e)))) ≠ 0)
    (hμ : ∑ l, planeLegMomentum pick slot σ p κ v l = 0) :
    let α := labelOfColour D ∘ a
    let μ := planeLegMomentum pick slot σ p κ v
    let u i := jetLabelSign (α i) • referenceWickAngularMomentum (μ (.inl i))
    planeColourOfLabel D ∘ α = a ∧
      (∀ i, planeRetainedMomenta α u (.inl i) = μ (.inl i)) ∧
      (∀ i, momentumNorm (D.A (u i)) < 2 * infraredScale D.shell j) ∧
      (∑ i, infraredPhysicalMomenta D.shell.p α u i) = 0 := by
  classical
  intro α μ u
  let P := packet7C3Parameters D
  let F := referenceWickAngularMomentumHom
  have hF (p : ReferenceSamplingPlane) : F p = referenceWickAngularMomentum p := rfl
  have hNeg (p : ℝ × ℝ) : momentumNorm (-p) = momentumNorm p := by
    simp [momentumNorm]
  have hBand (e : Fin q) :
      momentumNorm (D.A (F (p e))) < 2 * infraredScale D.shell j := by
    let t := P.chartInv (F (p e))
    have hpow : (0 : ℝ) < 2 ^ j := by positivity
    have hRadius : packet7InitialRadius D * P.sqrtDisc / 2 ^ j = 2 * infraredScale D.shell j := by
      unfold packet7InitialRadius infraredScale
      rw [← packet7C3_discriminant_eq D]
      change (2 * D.shell.dStar.val / P.sqrtDisc) * P.sqrtDisc / 2 ^ j =
        2 * (D.shell.dStar.val / 2 ^ j)
      field_simp [P.sqrtDisc_pos.ne']
    have hn := packet7C3_chartInv_momentumNorm D (F (p e))
    by_contra! h
    have hz : P.irShell (packet7InitialRadius D) j t = 0 := by
      apply routeB_irShell_eq_zero_of_le_depth P _ (packet7InitialRadius_pos D) j
      have h1 : packet7InitialRadius D * P.sqrtDisc ≤ 2 ^ j * momentumNorm (D.A (F (p e))) := by
        rw [div_eq_iff hpow.ne'] at hRadius
        nlinarith
      have h2 : planeNorm t * P.sqrtDisc = momentumNorm (D.A (F (p e))) := by
        have : planeNorm t = momentumNorm (D.A (F (p e))) / P.sqrtDisc := hn
        rw [this]; field_simp [P.sqrtDisc_pos.ne']
      have h3 : packet7InitialRadius D * P.sqrtDisc ≤ (2 ^ j * planeNorm t) * P.sqrtDisc := by
        calc _ ≤ _ := h1
          _ = _ := by rw [← h2]; ring
      exact le_of_mul_le_mul_right h3 P.sqrtDisc_pos
    have hn0 := Finset.prod_ne_zero_iff.mp hline e (Finset.mem_univ e)
    apply hn0
    rw [← hF, GMT20Parameters.shellMultiplier, absorbedShell, hz]
    simp
  have hSlot (i : Fin (f v)) :
      momentumNorm (D.A (F (μ (.inl i)))) < 2 * infraredScale D.shell j := by
    dsimp only [μ, planeLegMomentum]
    rcases pick.symm ⟨v,i⟩ with b | w
    · exact hBand (σ.symm b)
    · rcases w with w | z
      · change momentumNorm (D.A (F (-p w))) < 2 * infraredScale D.shell j
        rw [map_neg, map_neg, hNeg]
        exact hBand w
      · exact Fin.elim0 z
  have hSign (i : Fin (f v)) :
      jetLabelSign (α i) • u i = F (μ (.inl i)) := by
    rw [hF]
    simp only [u, jetLabelSign]
    split_ifs <;> simp
  refine ⟨funext fun i => planeColourOfLabel_labelOfColour D (a i), ?_, ?_, ?_⟩
  · intro i
    change referenceWickCenterMomentum (jetLabelSign (α i) • u i) = μ (.inl i)
    rw [hSign, hF, referenceWickCenterMomentum_angular]
  · intro i
    have hi := hSlot i
    rw [hF] at hi
    simp only [u, jetLabelSign]
    split_ifs <;> simpa only [one_smul, neg_smul, map_neg, hNeg] using hi
  · have hFermi := referenceWordMomentum_eq_zero_of_flavorNeutral D.shell.p
      (fun i => (α i, JetMultiIndex.zero)) ha
    rw [jetPhysicalMomentum_sum, hFermi, zero_add]
    letI hEmpty : IsEmpty (Fin (src v)) := by
      rw [hsrc]
      infer_instance
    have hSources : (∑ i, μ (.inr i)) = 0 := Finset.sum_eq_zero fun i _ => isEmptyElim i
    have hfields : (∑ i, μ (.inl i)) = 0 := by
      change (∑ l, μ l) = 0 at hμ
      rwa [Fintype.sum_sum_type, hSources, add_zero] at hμ
    unfold jetQuasiMomentum
    simp_rw [hSign]
    rw [← map_sum, hfields, map_zero]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
