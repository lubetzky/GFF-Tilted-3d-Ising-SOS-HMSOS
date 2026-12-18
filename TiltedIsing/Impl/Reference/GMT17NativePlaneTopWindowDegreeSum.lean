-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopWindowSector
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopWindowSector
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopWindowBareExpansion
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopBareSupport
import Mathlib.Tactic

/-! # Bounded positive incoming degrees in the clipped plane coefficient -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Classical

/-- At a rooted probe all nonzero clipped bare contractions are
included in the finite sum over positive degrees at most `2 * N`. -/
theorem planeTopClippedWord_eq_bounded_sectors {s m N : ℕ} {d : ℝ} (hN : 0 < N)
    (hd : d ≤ N) (v : ℝ) (w : Fin (2 * (m + 1)) → Leg) (hw : (w 0).1 = 0) :
    (∑' D : PlaneWickDatum (s + 1) m, if planeTopInputDiameter D w < d then
      planeWickTerm (planeCovariance 0 0) (planeBare (plaquetteParameter v)) w D else 0) =
    ∑ k : Fin (s + 1) → Fin (2 * N), planeTopClippedWickSector (fun i => (k i).val + 1) v d w := by
  let F (D : PlaneWickDatum (s + 1) m) := if planeTopInputDiameter D w < d then
    planeWickTerm (planeCovariance 0 0) (planeBare (plaquetteParameter v)) w D else 0
  let e := Equiv.sigmaFiberEquiv (PlaneWickDatum.degree (s := s + 1) (m := m))
  let G (k : Fin (s + 1) → ℕ) := ∑' D : {D : PlaneWickDatum (s + 1) m // D.degree = k}, F D.val
  let g (k : Fin (s + 1) → Fin (2 * N)) (i : Fin (s + 1)) := (k i).val + 1
  have hf : Summable F := by
    apply summable_of_hasFiniteSupport
    let U := @Finset.univ (PlaneTopBoxDatum N (s + 1) m) (planeTopBoxDatumFintype N (s + 1) m)
    refine (U.image PlaneTopBoxDatum.toWick).finite_toSet.subset fun D hD => ?_
    change F D ≠ 0 at hD
    by_cases h : planeTopInputDiameter D w < d
    · obtain ⟨B, rfl⟩ := planeTopBoxDatum_exists_of_clipped_ne_zero D w 0 hw hd h
        (by simpa only [F, ite_eq_left h] using hD)
      exact Finset.mem_image_of_mem _ (@Finset.mem_univ _ (planeTopBoxDatumFintype N (s + 1) m) B)
    · exact False.elim (hD (ite_eq_right h))
  have hg : Function.Injective g := by
    intro j k h
    funext i
    exact Fin.ext (Nat.add_right_cancel (congrFun h i))
  have hG (k : Fin (s + 1) → ℕ) (hk : k ∉ Finset.univ.image g) : G k = 0 := by
    have hF (D : {D : PlaneWickDatum (s + 1) m // D.degree = k}) : F D.val = 0 := by
      classical
      by_contra hn
      have hc : planeTopInputDiameter D.val w < d := by
        by_contra h
        exact hn (ite_eq_right h)
      have hW : planeWickTerm (planeCovariance 0 0) (planeBare (plaquetteParameter v)) w D.val ≠ 0 := by
        simpa only [F, ite_eq_left hc] using hn
      have hdeg (i : Fin (s + 1)) : 1 ≤ k i ∧ k i ≤ 2 * N := by
        let u (j : Fin (2 * (D.val.degree i + 1))) := planeDatumLeg D.val w ⟨i, j⟩
        have hu : planeBare (plaquetteParameter v) (D.val.degree i) u ≠ 0 := by
          intro hz
          apply hW
          by_cases h : (planeInternalSlots D.val).isEmpty
          · exact ite_eq_left h
          · rw [planeWickTerm, ite_eq_right h]
            apply mul_eq_zero_of_right
            exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [u, hz])
        have hbound := planeBare_degree_le_of_word_box (plaquetteParameter v) u
          (fun j => planeTopInput_mem_box D.val w 0 hw hd hc ⟨i, j⟩) hu
        rw [D.property] at hbound
        omega
      let j (i : Fin (s + 1)) : Fin (2 * N) := ⟨k i - 1, by have := hdeg i; omega⟩
      apply hk
      refine Finset.mem_image.mpr ⟨j, Finset.mem_univ _, funext fun i => ?_⟩
      change k i - 1 + 1 = k i
      have := (hdeg i).1
      omega
    simp only [G, hF, tsum_zero]
  change (∑' D, F D) = ∑ k, G (g k)
  rw [← e.tsum_eq]
  have hs : Summable (fun D => F (e D)) := e.summable_iff.mpr hf
  rw [hs.tsum_sigma]
  change (∑' k, G k) = ∑ k, G (g k)
  rw [← Finset.sum_image (f := G) hg.injOn]
  exact tsum_eq_sum hG

end TiltedIsing.Impl.Reference.GMT17Native
