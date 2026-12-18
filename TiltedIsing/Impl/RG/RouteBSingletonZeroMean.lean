-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import TiltedIsing.Impl.RG.RouteBProjectedBandProfileExistence
import TiltedIsing.Impl.RG.RouteBProjectedSmearedTests

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- Tested singleton equality extends to band profiles with vanishing
mean by subtracting two band profiles of nonzero mean. -/
private theorem singletonTest_of_nonzeroMean
    {r R : ℝ} (hr : 0 < r) (hπ : r ≤ Real.pi) (S : Set ℂ) (n : ℕ)
    (U V : SourceWord → Raw) (c : Fin 3)
    (hAnchor : ∀ B : Pt → ℂ, RouteBBandProfile r B →
      ∀ W ∈ ({U,V} : Set _), ∀ (a : Fin n → JetLeg) x,
        Summable (fun z => B z * W [(z,c)] n a x))
    (hTest : ∀ B : Pt → ℂ, RouteBBandProfile r B → (∑' x, B x) ≠ 0 →
      RouteBTestedEq R S n (routeBSmear₁ B c U) (routeBSmear₁ B c V))
    (A : Pt → ℂ) (hA : RouteBBandProfile r A) :
    RouteBTestedEq R S n (routeBSmear₁ A c U) (routeBSmear₁ A c V) := by
  by_cases hMean : (∑' x, A x) ≠ 0
  · exact hTest A hA hMean
  have hZero : (∑' x, A x) = 0 := not_ne_iff.mp hMean
  obtain ⟨B,hB,hBmean⟩ := exists_routeBBandProfile_fourier_ne_zero hπ
  have hB₀ : (∑' x, B x) ≠ 0 := by
    have h := hBmean (0 : ℝ × ℝ) (by simpa only [norm_zero] using hr)
    simpa [renormalizedLatticeCharacter, sourceMomentumDot] using h
  let C (z : Pt) := A z + B z
  have hC : RouteBBandProfile r C := by
    refine ⟨(hA.1.add hB.1).of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => norm_add_le _ _), ?_⟩
    intro θ hθ
    let ω (z : Pt) := renormalizedLatticeCharacter θ (selectedPatchFourierCoord z)
    have hSum (W : Pt → ℂ) (hW : RouteBBandProfile r W) :
        Summable (fun z => W z * ω z) := by
      apply Summable.of_norm
      simpa only [ω, norm_mul, renormalizedLatticeCharacter_norm, mul_one] using hW.1
    simp only [C, add_mul]
    rw [(hSum A hA).tsum_add (hSum B hB), hA.2 θ hθ, hB.2 θ hθ, add_zero]
  have hC₀ : (∑' x, C x) ≠ 0 := by
    unfold C
    rw [hA.1.of_norm.tsum_add hB.1.of_norm, hZero, zero_add]
    exact hB₀
  have hDiff (W : SourceWord → Raw) (hW : W ∈ ({U,V} : Set _))
      (a : Fin n → JetLeg) (x : Fin n → Pt) :
      routeBSmear₁ A c W n a x =
        routeBSmear₁ C c W n a x - routeBSmear₁ B c W n a x := by
    unfold routeBSmear₁
    simp only [C, add_mul]
    rw [(hAnchor A hA W hW a x).tsum_add (hAnchor B hB W hW a x), add_sub_cancel_right]
  intro φ hφ
  let T (a : Fin n → JetLeg) (x : Fin n → Pt) := ∏ l, φ.jetValue l (a l) (x l)
  obtain ⟨hCU,hCV,hCeq⟩ := hTest C hC hC₀ φ hφ
  obtain ⟨hBU,hBV,hBeq⟩ := hTest B hB hB₀ φ hφ
  have hu : U ∈ ({U,V} : Set _) := Set.mem_insert _ _
  have hv : V ∈ ({U,V} : Set _) := Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr rfl)
  have read (W : SourceWord → Raw) (hW : W ∈ ({U,V} : Set _))
      (hCW : ∀ a, Summable (fun x => routeBSmear₁ C c W n a x * T a x))
      (hBW : ∀ a, Summable (fun x => routeBSmear₁ B c W n a x * T a x)) :
      (∀ a, Summable (fun x => routeBSmear₁ A c W n a x * T a x)) ∧
        (∑ a, ∑' x, routeBSmear₁ A c W n a x * T a x) =
          (∑ a, ∑' x, routeBSmear₁ C c W n a x * T a x) -
          (∑ a, ∑' x, routeBSmear₁ B c W n a x * T a x) := by
    simp_rw [hDiff W hW, sub_mul]
    exact ⟨fun a => (hCW a).sub (hBW a), by
      simp_rw [(hCW _).tsum_sub (hBW _), Finset.sum_sub_distrib]⟩
  refine ⟨(read U hu hCU hBU).1, (read V hv hCV hBV).1, ?_⟩
  change (∑ a, ∑' x, routeBSmear₁ A c U n a x * T a x) =
    ∑ a, ∑' x, routeBSmear₁ A c V n a x * T a x
  rw [(read U hu hCU hBU).2, (read V hv hCV hBV).2, hCeq, hBeq]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
