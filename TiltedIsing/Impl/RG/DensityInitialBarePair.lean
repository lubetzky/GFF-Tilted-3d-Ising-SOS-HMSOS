-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityInitialBareDegree
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialBareTerm
import TiltedIsing.Impl.Reference.GMT17PureLocalGradientPhase
import Mathlib.Tactic

/-! # The signed finite-window coordinate of the bare singleton -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

private theorem orderingSign_finCongr [LinearOrder FieldOccurrence]
    {m n : ℕ} (h : m = n) (v : Fin n → FieldOccurrence) :
    initialEndpoint_orderingSign (v ∘ finCongr h) = initialEndpoint_orderingSign v := by
  subst m
  rfl

/-- The ordered two-field readout cancels the support sign and reads the
white input row in colour zero and the black input row in colour one. -/
theorem movingFirstStepBareSingleEdge_ordered_pair
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (q : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (E : TorusFirstTreesPlanarSourceEdge) (x y : HexCoord) :
    let patch := firstSourceFreePatch E.toFirstSourceEdge
    initialEndpoint_orderedSupport (movingFirstStepBareSingleEdge D β ξ K q L M sites E)
      ![((0 : Fin 4), x), ((1 : Fin 4), y)] =
      rgPlanarBerezinEdgeCoefficient K.weights (fun _ => 1) E.val *
        (K.externalKernel q (selectedPatchFourierCoord (-patch.white 0) - x) *
          K.externalKernel q (selectedPatchFourierCoord (-patch.black 0) - y)) := by
  intro patch
  classical
  letI : DecidableEq FieldOccurrence := (inferInstance : LinearOrder FieldOccurrence).toDecidableEq
  let v : Fin 2 → FieldOccurrence := ![((0 : Fin 4), x), ((1 : Fin 4), y)]
  let S := Finset.univ.image v
  have hv : Function.Injective v := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [v]
  have hS : FirstTreePhysicalSupport S := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    fin_cases i <;> simp [v]
  let d := firstTreeSupportWindowSize sites S
  let U := firstTreeWindowLabels sites d S
  have hsub := firstTreePhysicalSupport_subset_window sites S hS
  have hex (k : Fin 2) : ∃ b : Fin (2*d), firstTreeWindowOutput sites d b = v k := by
    have hk : v k ∈ S := Finset.mem_image_of_mem v (Finset.mem_univ k)
    have hmem := hsub hk
    simpa only [firstTreeWindowSupport, Finset.mem_image, Finset.mem_univ, true_and] using hmem
  choose gen hgen using hex
  have himage : Finset.univ.image gen = U := by
    ext b
    simp only [U, firstTreeWindowLabels, Finset.mem_preimage, S, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k, (hgen k).symm⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, firstTreeWindowOutput_injective sites d ((hgen k).trans hk)⟩
  let i : Fin (2*d) := gen 0
  let j : Fin (2*d) := gen 1
  have hi : i.val < d := by
    have h := congrArg Prod.fst (hgen 0)
    by_contra! hlt
    change (firstTreeWindowOutput sites d i).1 = 0 at h
    simp [firstTreeWindowOutput, show ¬ i.val < d by omega] at h
  have hj : ¬ j.val < d := by
    intro hlt
    have h := congrArg Prod.fst (hgen 1)
    change (firstTreeWindowOutput sites d j).1 = 1 at h
    simp [firstTreeWindowOutput, hlt] at h
  have hij : i < j := by
    change i.val < j.val
    omega
  have hUi : U = {i, j} := by
    rw [← show Finset.univ.image gen = U from himage]
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨t, rfl⟩
      fin_cases t <;> simp [i, j]
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have hUN : U.Nonempty := by rw [hUi]; exact Finset.insert_nonempty _ _
  have hCard : U.card = 2 := by simp [hUi, hij.ne]
  have hMono : StrictMono gen := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [i, j]
  have hOrder : gen = U.orderEmbOfFin hCard := Finset.orderEmbOfFin_unique hCard
    (fun k => himage ▸ Finset.mem_image_of_mem gen (Finset.mem_univ k)) hMono
  have hTuple : initialEndpoint_windowTuple sites d U = v ∘ finCongr hCard := by
    change (firstTreeWindowOutput sites d ∘ U.orderEmbOfFin rfl) = _
    have hReindex : (⇑(U.orderEmbOfFin rfl)) = gen ∘ finCongr hCard := by
      rw [hOrder]
      funext k
      exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
    rw [hReindex, ← Function.comp_assoc, show firstTreeWindowOutput sites d ∘ gen = v from funext hgen]
  have hSign : initialEndpoint_supportSign sites S = initialEndpoint_orderingSign v := by
    change initialEndpoint_orderingSign (initialEndpoint_windowTuple sites d U) = _
    rw [hTuple, orderingSign_finCongr]
  have hSq : initialEndpoint_orderingSign v * initialEndpoint_orderingSign v = 1 := by
    obtain ⟨σ, hσ⟩ := initialEndpoint_orderingSign_isSign v hv
    rw [hσ]
    rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
  unfold initialEndpoint_orderedSupport
  change initialEndpoint_orderingSign v * movingFirstStepBareSingleEdge D β ξ K q L M sites E S = _
  rw [movingFirstStepBareSingleEdge, if_pos hS]
  change initialEndpoint_orderingSign v * (initialEndpoint_supportSign sites S *
    torusFirstTreesMovingMarkedPlanarTerm D β ξ K q L M 1 E
      (firstTreeWindowSite sites d) U ⟨0, fun _ => .inr E⟩) = _
  rw [hSign, ← mul_assoc, hSq, one_mul,
    torusFirstTrees_movingMarkedPlanarTerm_singleton_nonempty _ _ _ _ _ _ _ _ _ _ _ hUN]
  dsimp only
  rw [hUi, TiltedIsing.Impl.Reference.coord_pair_ι_mul_ι hij]
  let a : Fin d := ⟨i.val, hi⟩
  let b : Fin d := ⟨j.val - d, by have := j.isLt; omega⟩
  have ha : Fin.cast (two_mul d) i = a.castAdd d := Fin.ext rfl
  have hb : Fin.cast (two_mul d) j = b.natAdd d := by apply Fin.ext; simp [b]; omega
  have hx : sites a.val = x := by
    have h := congrArg Prod.snd (hgen 0)
    change (firstTreeWindowOutput sites d i).2 = x at h
    simpa [firstTreeWindowOutput, a, hi] using h
  have hy : sites b.val = y := by
    have h := congrArg Prod.snd (hgen 1)
    change (firstTreeWindowOutput sites d j).2 = y at h
    simpa [firstTreeWindowOutput, b, hj] using h
  simp only [firstStepFamilyPatchOriginalExternal, Bool.true_eq, if_true, Bool.false_eq_true, if_false,
    firstTreeTwoColourVector, ha, hb, Fin.append_left, Fin.append_right,
    firstTreeWindowSite, hx, hy, one_mul, one_div, zero_mul, sub_zero]
  push_cast
  have hscale : (↑(Real.sqrt C.scale) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 C.scale_pos).ne'
  field_simp
  <;> ring

end TiltedIsing.Impl.RG
