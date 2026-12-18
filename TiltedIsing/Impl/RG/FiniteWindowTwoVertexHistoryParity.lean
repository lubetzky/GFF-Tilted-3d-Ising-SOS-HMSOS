-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowRowwiseReadout
public import TiltedIsing.Impl.RG.DressedReferenceParity
import Mathlib.Tactic

/-! # Centrality of the sourced finite two-slot history

The two ordered density insertions are even exterior elements. The UV Wick step and every
absorbed shell therefore keep the sourced history in the center, as required by the chain-rule
route for the same-history two-vertex jet (§5.7.1 [`sec:sharp-source-flow`]). -/

@[expose] public section

open TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Reference.GMT20Parameters
open TiltedIsing.Impl.Grassmann
open scoped SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

noncomputable section

private theorem packet9HistoryPhiMode_odd (b L : ℝ) (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
    parityMap _ (phiMode b L p n w) = -phiMode b L p n w := by
  classical
  unfold phiMode
  split_ifs
  · simp [phi, gen, parityMap]
  · simp

private theorem packet9HistoryModeField_odd (D : AdaptedInfraredCutoffData) (L : ℝ)
    (N : ℤ) (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
    parityMap _ (if packet7C3UVProfile.cutoff (packet7C3Parameters D) L N n = 0
      then (0 : Alg (irDim (gmt20NativeUVRadius N) L)) else
        phiMode (gmt20NativeUVRadius N) L p n w) =
      -(if packet7C3UVProfile.cutoff (packet7C3Parameters D) L N n = 0
        then (0 : Alg (irDim (gmt20NativeUVRadius N) L)) else
          phiMode (gmt20NativeUVRadius N) L p n w) := by
  by_cases h : packet7C3UVProfile.cutoff (packet7C3Parameters D) L N n = 0
  · simp [h]
  · simpa [h] using packet9HistoryPhiMode_odd (gmt20NativeUVRadius N) L p n w

private theorem packet9HistoryActualModeTerm_even (D : AdaptedInfraredCutoffData)
    (L : ℝ) (N : ℤ) {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (i : Fin m) (a d : ℤ × ℤ) (w : ℤˣ) :
    Packet9ReferenceEven (packet9Actual21ModeTerm D L N J i a d w) := by
  classical
  unfold Packet9ReferenceEven packet9Actual21ModeTerm
  simp only [map_smul, map_mul]
  rw [packet9HistoryModeField_odd D L N true a w,
    packet9HistoryModeField_odd D L N false d w]
  split_ifs <;> simp

private theorem packet9HistoryUVVertex_even (G : AdaptedInfraredCutoffData)
    (g L : ℝ) (N : ℤ) :
    Packet9ReferenceEven
      (gmt20NativeUVVertex (packet7C3Parameters G) packet7C3UVProfile
        packet7Gaussian (g : ℂ) L N) := by
  simp only [Packet9ReferenceEven, gmt20NativeUVVertex, map_smul, map_sum, map_mul]
  refine congrArg (fun V : Alg (irDim (gmt20NativeUVRadius N) L) =>
    ((g : ℂ) / (L : ℂ) ^ 6) • V) ?_
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> simp [packet9HistoryPhiMode_odd]

private theorem packet9HistoryRestrictModes_even {b c L : ℝ}
    {X : Alg (irDim b L)} (hX : Packet9ReferenceEven X) :
    Packet9ReferenceEven (gmt20NativeRestrictModes b c L X) := by
  have hmap {n m : ℕ} (f : Gen n →ₗ[ℂ] Gen m) :
      (parityMap (Gen m)).comp (ExteriorAlgebra.map f) =
        (ExteriorAlgebra.map f).comp (parityMap (Gen n)) := by
    apply ExteriorAlgebra.hom_ext
    ext v
    simp [parityMap]
  change parityMap _ (gmt20NativeRestrictModes b c L X) = _
  rw [gmt20NativeRestrictModes]
  change parityMap _ (ExteriorAlgebra.map _ X) = _
  rw [show parityMap _ (ExteriorAlgebra.map _ X) =
      ExteriorAlgebra.map _ (parityMap _ X) from DFunLike.congr_fun (hmap _) X, hX]

private theorem packet9HistoryEven_add {n : ℕ} {X Y : Alg n}
    (hX : Packet9ReferenceEven X) (hY : Packet9ReferenceEven Y) :
    Packet9ReferenceEven (X + Y) := by
  unfold Packet9ReferenceEven at hX hY ⊢
  rw [map_add, hX, hY]

private theorem packet9HistoryLogNormalized_even {n : ℕ} {X : Alg n}
    (hX : Packet9ReferenceEven X) : Packet9ReferenceEven (logNormalized X) := by
  unfold Packet9ReferenceEven at hX ⊢
  simp only [logNormalized, map_sum, map_smul, map_pow, map_sub, map_one, hX]

/-- Every value of the actual two-slot sourced history is even. The induction starts from the
two-field source monomials in the UV insertion and uses the parity-preserving Wick, logarithm, and
absorbed-shell operations at each later scale. -/
theorem packet9EntryHistory_even (w : Window) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (r : Fin m → PilotEntry w) (t : Fin m → ℂ) (j : ℕ) :
    Packet9ReferenceEven (entryHistory w g J r t j) := by
  induction j with
  | zero =>
      classical
      unfold entryHistory
      apply packet9HistoryRestrictModes_even
      apply packet9ReferenceWick_even
      apply packet9ReferenceExpTrunc_even
      apply packet9ReferenceSubstitute_even
      apply packet9HistoryEven_add
      · exact packet9HistoryUVVertex_even w.D g w.L w.M
      · unfold Packet9ReferenceEven
        simp only [map_sum, map_smul]
        apply Finset.sum_congr rfl
        intro i _
        rw [show parityMap _
            (packet9Actual21ModeTerm w.D w.L w.M J i
              (r i).1 (r i).2.1 (r i).2.2) =
              packet9Actual21ModeTerm w.D w.L w.M J i
                (r i).1 (r i).2.1 (r i).2.2 from
              packet9HistoryActualModeTerm_even w.D w.L w.M J i
                (r i).1 (r i).2.1 (r i).2.2]
  | succ k ih =>
      simp only [entryHistory, step, integrate]
      exact packet9ReferenceWick_even _ (packet9ReferenceExpTrunc_even
        (packet9ReferenceSubstitute_even
          (packet9ReferenceShellInput_even w.D w.L (zAt w g k)
            (packet9HistoryLogNormalized_even ih))))

/-- Every sourced history value is central because its exterior degree parity is even. -/
theorem packet9EntryHistory_center (w : Window) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (r : Fin m → PilotEntry w) (t : Fin m → ℂ) (j : ℕ) :
    entryHistory w g J r t j ∈
      Subalgebra.center ℂ (Alg (irDim (packet7InitialRadius w.D) w.L)) := by
  rw [Subalgebra.mem_center_iff]
  intro X
  exact (packet9EntryHistory_even w g J r t j).commute X |>.eq.symm

end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow
