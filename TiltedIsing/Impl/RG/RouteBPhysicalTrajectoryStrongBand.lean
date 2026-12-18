-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryStrongAction
import all TiltedIsing.Impl.Reference.NativeCoefficientPlateau
import TiltedIsing.Impl.RG.JetKernelOneStepWickMarkedRouting
import TiltedIsing.Impl.RG.JetKernelLowSymbolInterior
import all TiltedIsing.Impl.RG.CoefficientRgReferenceWickAliasConservation

/-! # Band bookkeeping for the strong conserved action

Band nesting between consecutive depths, admissibility from a band bound on the momenta, the
band of a routed line, and the band of the legs of a source-free quadratic vertex of a connected
matching with at least two vertices (the crossing-line argument). -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The shell-`j+1` band lies inside the shell-`j` band: the scale halves. -/
theorem routeB_leafBandAdmissible_of_succ (D : AdaptedInfraredCutoffData) (j : ℕ) {f : ℕ}
    (α : Fin f → Bool × Bool) (q : Fin f → ReferenceSamplingPlane)
    (h : RouteBLeafBandAdmissible D (j+1) α q) : RouteBLeafBandAdmissible D j α q := by
  intro hα
  obtain ⟨b, u, hb, hq, hu, hs⟩ := h hα
  refine ⟨b, u, hb, hq, fun i => ?_, hs⟩
  have hpos : 0 < infraredScale D.shell j := by
    simp [infraredScale, D.shell.dStar.property]
  have h1 := hu i
  rw [infraredScale_succ] at h1
  linarith

/-- A word of conserving momenta in the strict shell-`j` band is admissible. -/
theorem routeB_leafBandAdmissible_of_mem_band (D : AdaptedInfraredCutoffData) (j : ℕ) {f : ℕ}
    (a : Fin f → Bool × Bool) (q : Fin f → ReferenceSamplingPlane) (hsum : ∑ i, q i = 0)
    (hband : ∀ i, momentumNorm (D.A (referenceWickAngularMomentum (q i))) <
      2 * infraredScale D.shell j) :
    RouteBLeafBandAdmissible D j a q := by
  classical
  intro ha
  let F := referenceWickAngularMomentumHom
  have hF (p : ReferenceSamplingPlane) : F p = referenceWickAngularMomentum p := rfl
  have hNeg (p : ℝ × ℝ) : momentumNorm (-p) = momentumNorm p := by
    simp [momentumNorm]
  let α := labelOfColour D ∘ a
  let u i := jetLabelSign (α i) • referenceWickAngularMomentum (q i)
  have hSign (i : Fin f) : jetLabelSign (α i) • u i = F (q i) := by
    rw [hF]
    simp only [u, jetLabelSign]
    split_ifs <;> simp
  refine ⟨α, u, funext fun i => planeColourOfLabel_labelOfColour D (a i), ?_, ?_, ?_⟩
  · intro i
    change referenceWickCenterMomentum (jetLabelSign (α i) • u i) = q i
    rw [hSign, hF, referenceWickCenterMomentum_angular]
  · intro i
    have hi := hband i
    simp only [u, jetLabelSign]
    split_ifs <;> simpa only [one_smul, neg_smul, map_neg, hNeg] using hi
  · have hFermi := referenceWordMomentum_eq_zero_of_flavorNeutral D.shell.p
      (fun i => (α i, JetMultiIndex.zero)) ha
    rw [jetPhysicalMomentum_sum, hFermi, zero_add]
    unfold jetQuasiMomentum
    simp_rw [hSign]
    rw [← map_sum, hsum, map_zero]

/-- A routed line with nonvanishing shell-`j` multiplier at the native ratio carries a momentum in
the strict shell-`j` band. -/
theorem routeB_lineMomentum_mem_band_depth (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (s : ℤˣ) (p : ReferenceSamplingPlane)
    (hline : (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) j
      (nativeStepRatio D g j) s
      ((packet7C3Parameters D).chartInv (referenceWickAngularMomentum p)) ≠ 0) :
    momentumNorm (D.A (referenceWickAngularMomentum p)) < 2 * infraredScale D.shell j := by
  classical
  let P := packet7C3Parameters D
  let F := referenceWickAngularMomentumHom
  have hF (p : ReferenceSamplingPlane) : F p = referenceWickAngularMomentum p := rfl
  let t := P.chartInv (F p)
  have hpow : (0 : ℝ) < 2 ^ j := by positivity
  have hRadius : packet7InitialRadius D * P.sqrtDisc / 2 ^ j = 2 * infraredScale D.shell j := by
    unfold packet7InitialRadius infraredScale
    rw [← packet7C3_discriminant_eq D]
    change (2 * D.shell.dStar.val / P.sqrtDisc) * P.sqrtDisc / 2 ^ j =
      2 * (D.shell.dStar.val / 2 ^ j)
    field_simp [P.sqrtDisc_pos.ne']
  have hn := packet7C3_chartInv_momentumNorm D (F p)
  by_contra! h
  have h : 2 * infraredScale D.shell j ≤ momentumNorm (D.A (F p)) := h
  have hz : P.irShell (packet7InitialRadius D) j t = 0 := by
    apply routeB_irShell_eq_zero_of_le_depth P _ (packet7InitialRadius_pos D) j
    have h1 : packet7InitialRadius D * P.sqrtDisc ≤ 2 ^ j * momentumNorm (D.A (F p)) := by
      rw [div_eq_iff hpow.ne'] at hRadius
      nlinarith
    have h2 : planeNorm t * P.sqrtDisc = momentumNorm (D.A (F p)) := by
      have : planeNorm t = momentumNorm (D.A (F p)) / P.sqrtDisc := hn
      rw [this]; field_simp [P.sqrtDisc_pos.ne']
    have h3 : packet7InitialRadius D * P.sqrtDisc ≤ (2 ^ j * planeNorm t) * P.sqrtDisc := by
      calc _ ≤ _ := h1
        _ = _ := by rw [← h2]; ring
    exact le_of_mul_le_mul_right h3 P.sqrtDisc_pos
  apply hline
  rw [← hF, GMT20Parameters.shellMultiplier, absorbedShell, hz]
  simp

/-- A connected matching with at least two vertices has a contracted leg at every vertex. -/
theorem routeB_exists_contractedLeg_of_connected {r q t : ℕ} {f : Fin (r+1) → ℕ}
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (σ : Equiv.Perm (Fin q))
    (b w : Fin q → Fin (r+1))
    (hb : ∀ i, b i = (pick (.inl i)).1) (hw : ∀ i, w i = (pick (.inr (.inl i))).1)
    (hc : (diracWickContractionGraph b w σ).reachableSetoid = ⊤)
    (hr : 0 < r) (v : Fin (r+1)) :
    ∃ l : Fin (f v), (∃ e, pick.symm ⟨v,l⟩ = .inl e) ∨ (∃ e, pick.symm ⟨v,l⟩ = .inr (.inl e)) := by
  haveI : Nontrivial (Fin (r+1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨k, hk | hk⟩ := diracWickContractionGraph_exists_crossingAt b w σ hc v
  · have hx : (pick (.inl (σ k))).1 = v := (hb _).symm.trans hk.1
    rcases hpx : pick (.inl (σ k)) with ⟨xv, xl⟩
    rw [hpx] at hx
    change xv = v at hx
    subst hx
    exact ⟨xl, Or.inl ⟨σ k, by rw [← hpx]; simp⟩⟩
  · have hx : (pick (.inr (.inl k))).1 = v := (hw _).symm.trans hk.1
    rcases hpx : pick (.inr (.inl k)) with ⟨xv, xl⟩
    rw [hpx] at hx
    change xv = v at hx
    subst hx
    exact ⟨xl, Or.inr ⟨k, by rw [← hpx]; simp⟩⟩

/-- The legs of a source-free quadratic vertex with a contracted leg, on routed lines with
nonvanishing shell-`j` multipliers, are admissible at depth `j`: the exterior leg, if any, carries
the negative of the contracted one by conservation. -/
theorem routeB_quadraticChild_leafBandAdmissible
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) {r q t m : ℕ} {f src : Fin (r+1) → ℕ}
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (slot : Fin m → Σ i, Fin (src i)) (σ : Equiv.Perm (Fin q))
    (p : Fin q → ReferenceSamplingPlane) (κ : Fin t ⊕ Fin m → ReferenceSamplingPlane)
    (χ : Fin q → Bool) (v : Fin (r+1)) (hsrc : src v = 0) (hf : f v = 2)
    (a : Fin (f v) → Bool × Bool)
    (hline : (∏ e, (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) j
      (nativeStepRatio D g j) (if χ (σ e) then 1 else -1)
      ((packet7C3Parameters D).chartInv (referenceWickAngularMomentum (p e)))) ≠ 0)
    (hμ : ∑ l, planeLegMomentum pick slot σ p κ v l = 0)
    (hcontr : ∃ l : Fin (f v), (∃ e, pick.symm ⟨v,l⟩ = .inl e) ∨
      (∃ e, pick.symm ⟨v,l⟩ = .inr (.inl e))) :
    RouteBLeafBandAdmissible D j a (fun i => planeLegMomentum pick slot σ p κ v (.inl i)) := by
  classical
  let F := referenceWickAngularMomentumHom
  have hF (p : ReferenceSamplingPlane) : F p = referenceWickAngularMomentum p := rfl
  have hNeg (p : ℝ × ℝ) : momentumNorm (-p) = momentumNorm p := by
    simp [momentumNorm]
  have hBand (e : Fin q) :
      momentumNorm (D.A (referenceWickAngularMomentum (p e))) < 2 * infraredScale D.shell j :=
    routeB_lineMomentum_mem_band_depth D g j _ _ (Finset.prod_ne_zero_iff.mp hline e
      (Finset.mem_univ e))
  have hContrBand (l : Fin (f v))
      (h : (∃ e, pick.symm ⟨v,l⟩ = .inl e) ∨ (∃ e, pick.symm ⟨v,l⟩ = .inr (.inl e))) :
      momentumNorm (D.A (referenceWickAngularMomentum
        (planeLegMomentum pick slot σ p κ v (.inl l)))) < 2 * infraredScale D.shell j := by
    rcases h with ⟨e, he⟩ | ⟨e, he⟩
    · have : planeLegMomentum pick slot σ p κ v (.inl l) = p (σ.symm e) := by
        simp [planeLegMomentum, he]
      rw [this]
      exact hBand _
    · have : planeLegMomentum pick slot σ p κ v (.inl l) = -p e := by
        simp [planeLegMomentum, he]
      rw [this]
      change momentumNorm (D.A (F (-p e))) < _
      rw [map_neg, map_neg, hNeg]
      exact hBand _
  have hSources : (∑ i, planeLegMomentum pick slot σ p κ v (.inr i)) = 0 := by
    haveI : IsEmpty (Fin (src v)) := by
      rw [hsrc]
      infer_instance
    exact Finset.sum_eq_zero fun i _ => isEmptyElim i
  have hfields : (∑ i, planeLegMomentum pick slot σ p κ v (.inl i)) = 0 := by
    rwa [Fintype.sum_sum_type, hSources, add_zero] at hμ
  refine routeB_leafBandAdmissible_of_mem_band D j a _ hfields fun i => ?_
  obtain ⟨l, hl⟩ := hcontr
  by_cases hil : i = l
  · subst hil
    exact hContrBand _ hl
  · have hcard : Fintype.card (Fin (f v)) = 2 := by simp [hf]
    have huniv : (Finset.univ : Finset (Fin (f v))) = {i, l} := by
      symm
      apply Finset.eq_univ_of_card
      rw [Finset.card_pair hil, hcard]
    have hpair : planeLegMomentum pick slot σ p κ v (.inl i) =
        -planeLegMomentum pick slot σ p κ v (.inl l) := by
      rw [huniv, Finset.sum_pair hil] at hfields
      exact eq_neg_of_add_eq_zero_left hfields
    rw [hpair]
    change momentumNorm (D.A (F (-planeLegMomentum pick slot σ p κ v (.inl l)))) < _
    rw [map_neg, map_neg, hNeg]
    exact hContrBand l hl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
