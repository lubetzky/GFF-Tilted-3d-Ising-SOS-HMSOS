-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionBlackReceiveLimit
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionGenericWhite
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionTorusKernel
import Mathlib.Tactic

/-! # The white zero-jet receivers of the finite planar sections

On a finite planar section `V` the column of `(1 + Jᵀ G)⁻¹` at a white zero-jet emitter `(g, 0, xe)` has
entries `δ - coef f a · ∑_{y ∈ V} (D_V f)⁻¹ x' y · line_f (y - xe)` at the white compensating slots
`(f, a, x')` (`uvWhiteReceive_entries_generic`), where `D_V f = 1 + [red f (x - y)]_{x,y ∈ V}`. As
`V → ∞` the entries converge to `δ - coef f a · (ρ_f ⋆ line_f)(x' - xe)`. -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter MeasureTheory Lozenge Transfer PhysicalT3Successor
open scoped Topology Matrix Classical

/-- The white zero-jet rows of the finite-section receiving resolvent, in terms of the reduced
denominator `1 + [red f (x - y)]` and the plane line. -/
theorem uvSection_whiteReceive_entry
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) (M : ℝ)
    (hM : VacuumPlanarMemberInverseReserves P O M)
    (V : Finset Pt) {m : ℕ} (ix : Fin m ≃ JetLeg × V) (xe x' : V) (f g : Fin 2)
    (a : Option (Fin 2)) :
    (1 + (vacuumPlanarSpatial_windowCompensator P V ix).transpose *
        vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix)⁻¹
      (ix.symm ((jetWhiteLabel f, a.elim JetMultiIndex.zero JetMultiIndex.unit), x'))
      (ix.symm ((jetWhiteLabel g, JetMultiIndex.zero), xe)) =
    (if ix.symm ((jetWhiteLabel f, a.elim JetMultiIndex.zero JetMultiIndex.unit), x') =
        ix.symm ((jetWhiteLabel g, JetMultiIndex.zero), xe) then 1 else 0) -
    (if f = g then lastMode_compensatingJetCoefficient P f a *
      ∑ y : V, (1 + Matrix.of (fun u v : V => uvSectionReducedKernel P O f (u.val - v.val)))⁻¹ x' y *
        (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)).value
          ((jetBlackLabel f, JetMultiIndex.zero), y.val - xe.val)
          ((jetWhiteLabel f, JetMultiIndex.zero), 0) else 0) := by
  classical
  set G := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix with hGdef
  have hG (l l' : Fin 4) (α β : JetMultiIndex) (x y : V) :
      G (ix.symm ((l, α), x)) (ix.symm ((l', β), y)) =
        (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)).value
          ((l, α), x.val - y.val) ((l', β), 0) := by
    simp only [G, vacuumPlanarSpatial_sectionCutoffMatrix, Equiv.apply_symm_apply]
    simpa only [sub_add_cancel, zero_add] using
      (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)).translate y.val
        ((l, α), x.val - y.val) ((l', β), 0)
  have hb (u : Fin 2) : infraredLabelFlavor (jetBlackLabel u) = u := by fin_cases u <;> decide
  have hw (v : Fin 2) : infraredLabelFlavor (jetWhiteLabel v) = v := by fin_cases v <;> decide
  have hCol (x y : V) (u v : Fin 2) (a : JetMultiIndex) (h : u ≠ v) :
      G (ix.symm ((jetBlackLabel u, JetMultiIndex.zero), x))
        (ix.symm ((jetWhiteLabel v, a), y)) = 0 := by
    simp only [G, vacuumPlanarSpatial_sectionCutoffMatrix, Equiv.apply_symm_apply,
      sourceRGShellPairing, jetKernelOneStepShellPairingData, jetKernelOneStepShellPairing, hb,
      hw, h, and_false, ite_false]
  have hInt (u : Fin 2) (o : Option (Fin 2)) :=
    vacuumPlanarSpatial_sectionDiagonal_white_integrable P O hM 0 u o
  have hDeq (u : Fin 2) : (1 + Matrix.of (fun x y : V =>
      ∑ a : Option (Fin 2), lastMode_compensatingJetCoefficient P u a *
        G (ix.symm ((jetBlackLabel u, JetMultiIndex.zero), x))
          (ix.symm ((jetWhiteLabel u, a.elim JetMultiIndex.zero JetMultiIndex.unit), y))) :
      Matrix V V ℂ) = 1 + Matrix.of (fun x y : V => uvSectionReducedKernel P O u (x.val - y.val)) := by
    apply congrArg ((1 : Matrix V V ℂ) + ·)
    ext x y
    simp only [Matrix.of_apply, hG]
    exact vacuumPlanarSpatial_compensatedLine_eq_inverse O (vacuumPlanarSectionDiagonal O 0) P u
      (x.val - y.val) (hInt u)
  have hdet (u : Fin 2) : (1 + Matrix.of (fun x y : V =>
      ∑ a : Option (Fin 2), lastMode_compensatingJetCoefficient P u a *
        G (ix.symm ((jetBlackLabel u, JetMultiIndex.zero), x))
          (ix.symm ((jetWhiteLabel u, a.elim JetMultiIndex.zero JetMultiIndex.unit), y))) :
      Matrix V V ℂ).det ≠ 0 := by
    rw [hDeq]
    exact ((hM 0 u).2.2.2.2.2.2 V).1
  have hJ : vacuumPlanarSpatial_windowCompensator P V ix = ∑ f : Fin 2, ∑ a : Option (Fin 2),
      ∑ x : V, Matrix.single (ix.symm ((jetBlackLabel f, JetMultiIndex.zero), x))
        (ix.symm ((jetWhiteLabel f, a.elim JetMultiIndex.zero JetMultiIndex.unit), x))
        (lastMode_compensatingJetCoefficient P f a) := by
    unfold vacuumPlanarSpatial_windowCompensator
    rw [Fintype.sum_prod_type]
  obtain ⟨h1, -⟩ := uvWhiteReceive_entries_generic (lastMode_compensatingJetCoefficient P) ix G
    (vacuumPlanarSpatial_windowCompensator P V ix) hJ
    (fun x y f g a h => hCol x y f g a h)
    (fun f => 1 + Matrix.of (fun x y : V =>
      ∑ a : Option (Fin 2), lastMode_compensatingJetCoefficient P f a *
        G (ix.symm ((jetBlackLabel f, JetMultiIndex.zero), x))
          (ix.symm ((jetWhiteLabel f, a.elim JetMultiIndex.zero JetMultiIndex.unit), y)))) (fun f => rfl)
    hdet
  rw [h1 _ x' f a]
  congr 1
  by_cases hfg : f = g
  · subst hfg
    simp only [ite_true]
    congr 1
    rw [hDeq f]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hG]
  · simp only [hfg, ite_false]
    rw [Finset.sum_eq_zero (fun y _ => by rw [hCol y xe f g JetMultiIndex.zero hfg, mul_zero]),
      mul_zero]

/-- Row sums of the finite section of a summable kernel. -/
theorem uvKernel_finiteRowSum_le {f : Pt → ℂ} (hf : Summable fun z => ‖f z‖) {r : ℝ}
    (hr : ∑' z, ‖f z‖ ≤ r) (V : Finset Pt) (u : V) :
    ∑ v : V, ‖f (u.val - v.val)‖ ≤ r := by
  have hinj : Function.Injective (fun v : Pt => u.val - v) := fun a b h => sub_right_injective h
  calc ∑ v : V, ‖f (u.val - v.val)‖ = ∑ v ∈ V, ‖f (u.val - v)‖ := Finset.sum_coe_sort V (fun v => ‖f (u.val - v)‖)
    _ = ∑ z ∈ V.image (fun v => u.val - v), ‖f z‖ := by
        rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    _ ≤ ∑' z, ‖f z‖ := hf.sum_le_tsum _ (fun _ _ => norm_nonneg _)
    _ ≤ r := hr

/-- The finite-section inverse entries are bounded by `2` when the kernel has mass at most `1/2`. -/
theorem uvKernel_finiteInverse_entry_le {f : Pt → ℂ} (hf : Summable fun z => ‖f z‖)
    (hr : ∑' z, ‖f z‖ ≤ 1 / 2) (V : Finset Pt) (u v : V) :
    ‖(1 + Matrix.of (fun a b : V => f (a.val - b.val)))⁻¹ u v‖ ≤ 2 := by
  have h := PhysicalT3Successor.uvResolvent_rowSum_le
    (Matrix.of (fun a b : V => f (a.val - b.val))) (q := 1 / 2) (by norm_num)
    (fun u => by simpa only [Matrix.of_apply] using uvKernel_finiteRowSum_le hf hr V u) u
  have h2 : ‖(1 + Matrix.of (fun a b : V => f (a.val - b.val)))⁻¹ u v‖ ≤
      ∑ w, ‖(1 + Matrix.of (fun a b : V => f (a.val - b.val)))⁻¹ u w‖ :=
    Finset.single_le_sum (f := fun w => ‖(1 + Matrix.of (fun a b : V => f (a.val - b.val)))⁻¹ u w‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ v)
  have h3 : ((1 : ℝ) - 1 / 2)⁻¹ = 2 := by norm_num
  rw [h3] at h
  exact h2.trans h

/-- The finite-section column sums `∑_{y ∈ V} (1 + [f])⁻¹ x' y · c(y - xe)` converge to the plane
convolution of the resolvent kernel with the `ℓ¹` column `c`. -/
theorem uvKernel_finiteSection_inverseColumn_tendsto {f c : Pt → ℂ} (hf : Summable fun z => ‖f z‖)
    (hr : ∑' z, ‖f z‖ ≤ 1 / 2) (hc : Summable fun z => ‖c z‖) (x' xe : Pt) :
    Tendsto (fun V : Finset Pt =>
      if hx : x' ∈ V then ∑ y : V,
        (1 + Matrix.of (fun a b : V => f (a.val - b.val)))⁻¹ ⟨x', hx⟩ y * c (y.val - xe) else 0)
      atTop (𝓝 (uvKernelConv (uvKernelRes (fun z => -f z)) c (x' - xe))) := by
  let ρ := uvKernelRes (fun z => -f z)
  let F (V : Finset Pt) (y : Pt) : ℂ :=
    if hx : x' ∈ V then (if hy : y ∈ V then
      (1 + Matrix.of (fun a b : V => f (a.val - b.val)))⁻¹ ⟨x', hx⟩ ⟨y, hy⟩ * c (y - xe) else 0)
    else 0
  have hshift : Summable fun y : Pt => ‖c (y - xe)‖ :=
    ((Equiv.subRight xe).summable_iff (f := fun z => ‖c z‖)).mpr hc
  have hbound : ∀ V y, ‖F V y‖ ≤ 2 * ‖c (y - xe)‖ := by
    intro V y
    simp only [F]
    split_ifs with hx hy
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (uvKernel_finiteInverse_entry_le hf hr V ⟨x', hx⟩ ⟨y, hy⟩)
        (norm_nonneg _)
    · rw [norm_zero]; positivity
    · rw [norm_zero]; positivity
  have hlim (y : Pt) : Tendsto (fun V => F V y) atTop (𝓝 (ρ (x' - y) * c (y - xe))) := by
    have h := (uvKernel_finiteSection_inverse_tendsto hf hr (by norm_num : (1 / 2 : ℝ) < 1) x' y).mul_const
      (c (y - xe))
    refine h.congr fun V => ?_
    simp only [F]
    split_ifs <;> simp
  have hT := tendsto_tsum_of_dominated_convergence (𝓕 := (atTop : Filter (Finset Pt)))
    (f := F) (g := fun y => ρ (x' - y) * c (y - xe)) (bound := fun y => 2 * ‖c (y - xe)‖)
    (hshift.mul_left 2) hlim (Eventually.of_forall hbound)
  have hconv : (∑' y : Pt, ρ (x' - y) * c (y - xe)) = uvKernelConv ρ c (x' - xe) := by
    unfold uvKernelConv
    rw [← (Equiv.addRight xe).tsum_eq (fun y => ρ (x' - y) * c (y - xe))]
    refine tsum_congr fun u => ?_
    simp only [Equiv.coe_addRight]
    rw [show x' - (u + xe) = x' - xe - u by abel, add_sub_cancel_right]
  rw [← hconv]
  refine hT.congr fun V => ?_
  by_cases hx : x' ∈ V
  · simp only [hx, dite_true]
    rw [tsum_eq_sum (s := V) (fun y hy => by simp [F, hy]), ← Finset.sum_coe_sort V (F V)]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [F, hx, y.2, dite_true]
  · simp [hx, F]

/-- The white zero-jet receiving entries of the finite sections converge to `δ - coef · (ρ ⋆ line)`,
with cross-flavour entries `δ`-only (zero for `f ≠ g`). -/
theorem uvSection_whiteReceive_tendsto
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) (M : ℝ)
    (hM : VacuumPlanarMemberInverseReserves P O M) {κ s c₁ cΓ : ℝ}
    (H : JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0))
      κ s c₁ cΓ)
    (m : Finset Pt → ℕ) (ix : (V : Finset Pt) → Fin (m V) ≃ JetLeg × V)
    (f g : Fin 2) (a : Option (Fin 2)) (xe x' : Pt) :
    Tendsto (fun V : Finset Pt =>
      if hx : xe ∈ V then
        if hy : x' ∈ V then
          (1 + (vacuumPlanarSpatial_windowCompensator P V (ix V)).transpose *
              vacuumPlanarSpatial_sectionCutoffMatrix O 0 V (ix V))⁻¹
            ((ix V).symm ((jetWhiteLabel f, a.elim JetMultiIndex.zero JetMultiIndex.unit),
              ⟨x', hy⟩))
            ((ix V).symm ((jetWhiteLabel g, JetMultiIndex.zero), ⟨xe, hx⟩))
        else 0
      else 0)
      atTop (𝓝 ((if f = g ∧ a = none ∧ x' = xe then (1 : ℂ) else 0) -
        (if f = g then lastMode_compensatingJetCoefficient P f a *
          uvKernelConv (uvKernelRes (fun z => -uvSectionReducedKernel P O f z))
            (uvSectionPlaneLine O f JetMultiIndex.zero JetMultiIndex.zero) (x' - xe) else 0))) := by
  have hδ (V : Finset Pt) (hx : xe ∈ V) (hy : x' ∈ V) :
      ((ix V).symm ((jetWhiteLabel f, a.elim JetMultiIndex.zero JetMultiIndex.unit), ⟨x', hy⟩) =
        (ix V).symm ((jetWhiteLabel g, JetMultiIndex.zero), ⟨xe, hx⟩)) ↔
        (f = g ∧ a = none ∧ x' = xe) := by
    rw [(ix V).symm.injective.eq_iff]
    constructor
    · intro h
      have h2 : (jetWhiteLabel f, a.elim JetMultiIndex.zero JetMultiIndex.unit) =
          (jetWhiteLabel g, JetMultiIndex.zero) := congrArg Prod.fst h
      have h3 : x' = xe := congrArg (fun z => z.2.val) h
      exact ⟨uvWhiteLabel_injective (congrArg Prod.fst h2),
        @uvJetElim_injective a none (congrArg Prod.snd h2), h3⟩
    · rintro ⟨h1, h2, h3⟩
      subst h1 h2 h3
      rfl
  obtain ⟨_, _, hs, hrow, -⟩ := hM 0 f
  have hc : Summable fun z => ‖uvSectionPlaneLine O f JetMultiIndex.zero JetMultiIndex.zero z‖ :=
    (uvSectionPlaneLine_l1_le H f JetMultiIndex.zero JetMultiIndex.zero).1
  have hcol := uvKernel_finiteSection_inverseColumn_tendsto (f := uvSectionReducedKernel P O f)
    (c := uvSectionPlaneLine O f JetMultiIndex.zero JetMultiIndex.zero) hs hrow hc x' xe
  let Lfun (V : Finset Pt) : ℂ := (if f = g ∧ a = none ∧ x' = xe then (1 : ℂ) else 0) -
    (if f = g then lastMode_compensatingJetCoefficient P f a *
      (if hx : x' ∈ V then ∑ y : V,
        (1 + Matrix.of (fun u v : V => uvSectionReducedKernel P O f (u.val - v.val)))⁻¹ ⟨x', hx⟩ y *
          uvSectionPlaneLine O f JetMultiIndex.zero JetMultiIndex.zero (y.val - xe) else 0) else 0)
  have hLt : Tendsto Lfun atTop (𝓝 ((if f = g ∧ a = none ∧ x' = xe then (1 : ℂ) else 0) -
      (if f = g then lastMode_compensatingJetCoefficient P f a *
        uvKernelConv (uvKernelRes (fun z => -uvSectionReducedKernel P O f z))
          (uvSectionPlaneLine O f JetMultiIndex.zero JetMultiIndex.zero) (x' - xe) else 0))) := by
    by_cases hfg : f = g
    · subst hfg
      simp only [Lfun, true_and, ite_true]
      exact tendsto_const_nhds.sub (hcol.const_mul _)
    · simp only [Lfun, hfg, false_and, ite_false, sub_zero]
      exact tendsto_const_nhds
  refine hLt.congr' ?_
  filter_upwards [eventually_ge_atTop ({xe, x'} : Finset Pt)] with V hV
  have hx : xe ∈ V := hV (by simp)
  have hy : x' ∈ V := hV (by simp)
  simp only [Lfun, hx, hy, dite_true]
  rw [uvSection_whiteReceive_entry P O M hM V (ix V) ⟨xe, hx⟩ ⟨x', hy⟩ f g a]
  simp only [hδ V hx hy]
  rfl

end TiltedIsing.Impl.RG.Packet3

