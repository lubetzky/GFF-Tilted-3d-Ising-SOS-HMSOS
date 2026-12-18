-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardGaussianLabelledProduct
import all TiltedIsing.Impl.Reference.ReceivingLabelledSeries
import Mathlib.Tactic

/-! # Ordinary-order convolution of the connected two-mark insertion -/

public section

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open Grassmann TiltedIsing.Impl.Reference.Packet7R1

/-- Collapsing the distinct ordinary labels gives the binomial convolution
of the two one-mark cumulants, together with the mixed cumulant. -/
theorem wardGaussianCumulant_repeated_productSlot
    {m n : ℕ} (C : Matrix (Fin m) (Fin m) ℂ) (X J K : GaussianExternalAlgebra m n)
    (hX : parityMap _ X = X) (hJ : parityMap _ J = J) (hK : parityMap _ K = K) (r : ℕ) :
    let mark (Y : GaussianExternalAlgebra m n) (k : ℕ) :=
      gaussianCovarianceJointCumulant C (Fin.lastCases Y (fun _ : Fin k => X))
    mark (J*K) r =
      gaussianCovarianceJointCumulant C (Fin.lastCases K (Fin.lastCases J (fun _ : Fin r => X))) +
        ∑ k ∈ Finset.range (r+1), (r.choose k : ℂ) • (mark J k * mark K (r-k)) := by
  classical
  intro mark
  let S := Finset.univ.map (Fin.castAddEmb 3 : Fin r ↪ Fin (r+3))
  let p : Fin (r+3) := ⟨r, by omega⟩
  let q : Fin (r+3) := ⟨r+1, by omega⟩
  let g : Fin (r+3) := ⟨r+2, by omega⟩
  let A (i : Fin (r+3)) := if i = p then J else if i = q then K else if i = g then J*K else X
  have hpq : p ≠ q := fun h => by have := congrArg Fin.val h; dsimp [p,q] at this; omega
  have hpg : p ≠ g := fun h => by have := congrArg Fin.val h; dsimp [p,g] at this; omega
  have hqg : q ≠ g := fun h => by have := congrArg Fin.val h; dsimp [q,g] at this; omega
  have hp : p ∉ S := by
    simp only [S, p, Finset.mem_map, Finset.mem_univ, true_and, Fin.ext_iff,
      Fin.castAddEmb_apply, Fin.val_castAdd]
    rintro ⟨x, hx⟩
    exact (Nat.ne_of_lt x.isLt) hx
  have hq : q ∉ S := by simp [S, q, Fin.ext_iff]; omega
  have hg : g ∉ S := by simp [S, g, Fin.ext_iff]; omega
  have hSc : S.card = r := by simp [S]
  have hAp : A p = J := by simp [A]
  have hAq : A q = K := by simp [A, hpq.symm]
  have hAg : A g = J*K := by simp [A, hpg.symm, hqg.symm]
  have hA₀ (i : Fin (r+3)) (hi : i ∈ S) : A i = X := by
    have hne (j : Fin (r+3)) (hj : j ∉ S) : i ≠ j := fun h => hj (h ▸ hi)
    simp [A, hne p hp, hne q hq, hne g hg]
  have hA (i : Fin (r+3)) : parityMap _ (A i) = A i := by
    simp only [A]
    split_ifs <;> simp only [hX, hJ, hK, map_mul]
  have hcomm (i j : Fin (r+3)) : Commute (A i) (A j) :=
    gaussianExternal_commute_of_parity _ _ (hA i)
  let M (T : Finset (Fin (r+3))) := gaussianCovarianceJointCumulant C (fun i : T => A i)
  have hSingle (T : Finset (Fin (r+3))) (hT : T ⊆ S) (i : Fin (r+3)) (hi : i ∉ S) :
      M (insert i T) = mark (A i) T.card := by
    let e : Fin T.card ≃ T := (finCongr (Fintype.card_coe T).symm).trans (Fintype.equivFin T).symm
    unfold M mark
    rw [referenceUV_gaussianCovarianceJointCumulant_insert_last C T i (fun h => hi (hT h)) e A hcomm]
    have hOrd : (fun l => A (e l)) = fun _ : Fin T.card => X :=
      funext fun l => hA₀ _ (hT (e l).property)
    rw [hOrd]
  have hDouble :
      M (insert q (insert p S)) =
        gaussianCovarianceJointCumulant C (Fin.lastCases K (Fin.lastCases J (fun _ : Fin r => X))) := by
    let φ : Fin r ≃ S := (finCongr (by rw [Fintype.card_coe, hSc])).trans (Fintype.equivFin S).symm
    unfold M
    rw [referenceUV_gaussianCovarianceJointCumulant_insert_two_last C S p q hp hq hpq φ
      A hcomm X (fun l => hA₀ _ l.property), hAp, hAq]
  have hm := wardGaussianCumulant_labels_productSlot C A hA g p q
    (by rw [hAg,hAp,hAq]) S hg hp hq hpq
  change M (insert g S) = M (insert q (insert p S)) + _ at hm
  rw [hSingle _ (Finset.Subset.refl S) _ hg, hAg, hSc, hDouble] at hm
  rw [hm]
  congr 1
  calc
    _ = ∑ T ∈ S.powerset, mark J T.card * mark K (r - T.card) := by
      apply Finset.sum_congr rfl
      intro T hT
      have hs := Finset.mem_powerset.mp hT
      change M (insert p T) * M (insert q (S \ T)) = _
      rw [hSingle _ hs _ hp, hSingle _ Finset.sdiff_subset _ hq, hAp, hAq,
        Finset.card_sdiff_of_subset hs, hSc]
    _ = _ := by
      have hs := Finset.sum_powerset_apply_card (fun k => mark J k * mark K (r-k)) (x := S)
      rw [hSc] at hs
      simpa only [Nat.cast_smul_eq_nsmul ℂ] using hs

end TiltedIsing.Impl.RG.Weak51.WardMerger
