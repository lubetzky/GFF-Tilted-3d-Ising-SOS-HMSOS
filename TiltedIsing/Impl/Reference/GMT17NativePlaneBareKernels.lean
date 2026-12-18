-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneBareWordSum
import all TiltedIsing.Impl.Reference.GMT17NativeConnectedReadout
import Mathlib.Tactic

/-! # The physical bare quartic and higher plane kernels

At each fixed degree, the physical finite coefficient eventually
equals the plane coefficient. The length selected by the degree
eventually lies below the period, so it uses its proper-interval
activity.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock Filter

private theorem phaseStrippedKernel_word_zero_of_degree_ne (n : ℕ)
    {k t : ℕ} (w : Fin k → Leg) (p : Fin t → Gen (pairCount n)) (hkt : k ≠ t) :
    phaseStrippedKernel n (ExteriorAlgebra.ιMulti ℂ t p) w = 0 := by
  unfold phaseStrippedKernel
  apply mul_eq_zero_of_right
  refine Finset.sum_eq_zero fun S _ => ?_
  split_ifs with hS
  · rw [word_coord_eq_zero_of_card_ne p S (hS.trans_ne hkt), zero_mul]
  · rfl

private theorem contourOffset_injective (b : Bool) (m : ℕ) :
    Function.Injective (contourOffset b m) := by
  intro i j h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  apply Fin.ext
  cases b <;>
    simp [contourOffset, transverseDirection, bondDirection, e₁, e₂] at h₁ h₂ <;>
    omega

/-- The plane quartic-degree kernel of the physical bare plaquette in
the signed convention of (6.5) and (6.6). -/
noncomputable def planeBareQuarticKernel (v : ℝ) (w : Fin 4 → Leg) : ℂ :=
  (2 * plaquetteActivity v) * ∑ i : Fin 4,
    planeBareWordKernel (fun j => (w 0).1 - plaquetteOffset i + plaquetteOffset j) w

/-- The plane bare degree-`2m` interaction for the proper contours of
length `m ≥ 3`, from (2.44), (2.48) and (2.52). -/
noncomputable def planeBareHigherKernel (v : ℝ) (m : ℕ) (root : Fin (2 * m))
    (w : Fin (2 * m) → Leg) : ℂ :=
  ∑ b : Bool, ((-1 : ℂ) ^ m * plaquetteActivity v ^ (m - 1) * bondPrefactor b ^ m) *
    ∑ i : Fin (2 * m),
      planeBareWordKernel (fun j => (w root).1 - contourOffset b m i + contourOffset b m j) w

/-- The actual regulated bare four-field kernel stabilizes at the
physical plane plaquette kernel for every fixed lifted word. -/
theorem bareQuarticKernel_eventually_eq_plane (v : ℝ) (w : Fin 4 → Leg) :
    ∀ᶠ n : ℕ in atTop, phaseStrippedKernel n (barePotential n v) w = planeBareQuarticKernel v w := by
  have h := translatedBareWord_kernel_eventually_eq_plane (by decide : Even 4) 0 w
    plaquetteOffset (by decide : Function.Injective plaquetteOffset)
  filter_upwards [h] with n hn
  have hH := phaseStrippedKernel_bareHigher_four n v w
  let P := kernelLinear n w
  have hP (V : Alg (pairCount n)) : P V = phaseStrippedKernel n V w := kernelLinear_apply n w V
  rw [← hP, barePotential, map_add, map_smul, map_sum, hP (bareHigher n v), hH, add_zero]
  simp_rw [hP, plaquetteVertex, hn, planeBareQuarticKernel, smul_eq_mul]

/-- Each actual regulated bare higher-degree kernel stabilizes at its
proper-contour plane kernel for fixed lifted external legs. -/
theorem bareHigherKernel_eventually_eq_plane (v : ℝ) (m : ℕ) (hm : 3 ≤ m)
    (root : Fin (2 * m)) (w : Fin (2 * m) → Leg) :
    ∀ᶠ n : ℕ in atTop,
      phaseStrippedKernel n (barePotential n v) w = planeBareHigherKernel v m root w := by
  have hc (b : Bool) := translatedBareWord_kernel_eventually_eq_plane (even_two_mul m)
    root w (contourOffset b m) (contourOffset_injective b m)
  filter_upwards [eventually_all.mpr hc, eventually_ge_atTop m,
    contourActivity_eventually_eq_plane m (plaquetteActivity v)] with n hn hnₘ hact
  have hmL : m < side n := by unfold side; omega
  let P := kernelLinear n w
  have hP (V : Alg (pairCount n)) : P V = phaseStrippedKernel n V w := kernelLinear_apply n w V
  rw [← hP, barePotential, map_add, map_smul, map_sum]
  have hquartic (x : Site n) : P (plaquetteVertex n (liftSite x)) = 0 := by
    rw [hP, plaquetteVertex]
    exact phaseStrippedKernel_word_zero_of_degree_ne n w _ (by omega)
  simp only [hquartic, Finset.sum_const_zero, smul_zero, zero_add]
  unfold bareHigher planeBareHigherKernel
  simp only [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hlength (x : Site n) :
      (∑ k ∈ Finset.Icc 3 (side n),
        P (if countContour b k x then contourVertex n v b k (liftSite x) else 0)) =
      P (contourVertex n v b m (liftSite x)) := by
    rw [Finset.sum_eq_single_of_mem m (Finset.mem_Icc.mpr ⟨hm, hmL.le⟩)]
    · simp [countContour, hmL]
    · intro k _ hk
      by_cases hc : countContour b k x
      · rw [ite_eq_left hc, contourVertex, map_smul, hP,
          phaseStrippedKernel_word_zero_of_degree_ne n w _ (by omega), smul_zero]
      · rw [ite_eq_right hc, map_zero]
  simp_rw [hlength, contourVertex, hact, map_smul, hP, smul_eq_mul]
  rw [← Finset.mul_sum, hn b]

end TiltedIsing.Impl.Reference.GMT17Native
