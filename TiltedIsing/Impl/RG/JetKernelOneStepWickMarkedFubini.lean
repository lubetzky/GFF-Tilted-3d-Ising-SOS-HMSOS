-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepWickMarkedProduct
public import TiltedIsing.Impl.RG.JetKernelOneStepWickSplitFubini
import Mathlib.Tactic

/-! # Fubini with all outside and marked positions kept independent -/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Outside words determine the label and position of every occurrence
whose owner differs from the marked vertex. -/
theorem jetWick_eq_at_outside_of_markedCoordinates {s N : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) N) (i : Fin s)
    {L X : Type*} (v v' : Fin N → L × X)
    (h : (jetWickMarkedCoordinates a i v).1 = (jetWickMarkedCoordinates a i v').1)
    (j : Fin N) (hj : a.owner j ≠ i) :
    v j = v' j := by
  have he := congrFun (congrFun h ⟨a.owner j, hj⟩) (a.wordSlot j)
  change v ((a.words (a.owner j)).get (a.wordSlot j)) =
    v' ((a.words (a.owner j)).get (a.wordSlot j)) at he
  simpa only [a.get_wordSlot j] using he

/-- The signed outside coefficient is independent of the entire
marked label word and the entire marked position word. -/
theorem jetWickMarkedCoefficient_congr_outside
    {p : Fin 2 → ℝ × ℝ} {s q n : ℕ} {R : ℝ}
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n)) (i : Fin s)
    (mask : (j : Fin s) → (Fin (a.words j).length → JetLeg) → Prop)
    (K : Fin s → JetKernel p) (φ : JetLowFamily R n)
    (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin q))
    (v v' : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
    (h : ∀ j, a.owner j ≠ i → v j = v' j) :
    jetWickMarkedCoefficient g a i mask K φ π σ v =
      jetWickMarkedCoefficient g a i mask K φ π σ v' := by
  have hwords (j : Fin s) (hj : j ≠ i) (t : Fin (a.words j).length) :
      v ((a.words j).get t) = v' ((a.words j).get t) :=
    h _ (fun he => hj ((a.support j _ (List.get_mem _ t)).symm.trans he))
  have h₁ :
      (∏ j : Fin s, if j = i then 1 else
        jetKernelOneStepMaskedInput a mask K j (fun t => (v ((a.words j).get t)).1)
          (fun t => (v ((a.words j).get t)).2)) =
      ∏ j : Fin s, if j = i then 1 else
        jetKernelOneStepMaskedInput a mask K j (fun t => (v' ((a.words j).get t)).1)
          (fun t => (v' ((a.words j).get t)).2) := by
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : j = i
    · simp [hj]
    · simp only [ite_eq_right hj]
      congr 1
      · funext t
        exact congrArg Prod.fst (hwords j hj t)
      · funext t
        exact congrArg Prod.snd (hwords j hj t)
  have h₂ (k : Fin q) :
      jetWickOutsideLine a i σ g v k = jetWickOutsideLine a i σ g v' k := by
    unfold jetWickOutsideLine
    by_cases hb : a.blackVertex (σ k) = i <;> by_cases hw : a.whiteVertex k = i
    · simp [hb, hw]
    · simp [hb, hw]
    · simp [hb, hw]
    · simp only [ite_eq_right hb, ite_eq_right hw,
        h (jetWickMatchedBlack σ k) hb, h (jetWickMatchedWhite k) hw]
  have h₃ (j : Fin n) :
      (if a.owner (Fin.natAdd (q + q) j) = i then 1 else
        φ.jetValue (π j) (v (Fin.natAdd (q + q) j)).1 (v (Fin.natAdd (q + q) j)).2) =
      if a.owner (Fin.natAdd (q + q) j) = i then 1 else
        φ.jetValue (π j) (v' (Fin.natAdd (q + q) j)).1 (v' (Fin.natAdd (q + q) j)).2 := by
    split_ifs with hj
    · rfl
    · rw [h _ hj]
  unfold jetWickMarkedCoefficient
  rw [h₁]
  simp only [h₂, h₃]

/-- The outside coefficient does not use the marked input kernel. -/
theorem jetWickMarkedCoefficient_congr_otherKernels
    {p : Fin 2 → ℝ × ℝ} {s q n : ℕ} {R : ℝ}
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n)) (i : Fin s)
    (mask : (j : Fin s) → (Fin (a.words j).length → JetLeg) → Prop)
    (K L : Fin s → JetKernel p) (h : ∀ j, j ≠ i → K j = L j)
    (φ : JetLowFamily R n) (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin q))
    (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :
    jetWickMarkedCoefficient g a i mask K φ π σ v =
      jetWickMarkedCoefficient g a i mask L φ π σ v := by
  unfold jetWickMarkedCoefficient
  congr 3
  apply Finset.prod_congr rfl
  intro j _
  by_cases hj : j = i
  · simp [hj]
  · simp [hj, jetKernelOneStepMaskedInput, h j hj]

/-- The marked family gets the first-summable presentation by a single
transposition. Alternation supplies exactly the transposition sign. -/
theorem jetWick_lowForm_eq_signed_anchor
    {p : Fin 2 → ℝ × ℝ} {R : ℝ} (K : JetKernel p)
    (d : ℕ) (ψ : JetLowFamily R (d + 2)) (j : Fin (d + 2))
    (hj : ∀ a, Summable (fun x => ‖ψ.jetValue j a x‖)) :
    let σ := Equiv.swap (0 : Fin (d + 2)) j
    let ψ' : JetLowFamily R (d + 2) := fun t => ψ (σ t)
    ψ'.SummableFirst ∧ K.lowForm d ψ = (Equiv.Perm.sign σ : ℂ) * K.lowForm d ψ' := by
  intro σ ψ'
  refine ⟨?_, ?_⟩
  · intro a
    change Summable (fun x => ‖ψ.jetValue (σ 0) a x‖)
    simpa [σ] using hj a
  · have hs : (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign σ : ℂ) = 1 := by
      rcases Int.isUnit_iff.mp (Equiv.Perm.sign σ).isUnit with h | h <;> simp [h]
    change K.lowForm d ψ = (Equiv.Perm.sign σ : ℂ) * K.lowForm d (fun t => ψ (σ t))
    rw [K.lowForm_permute, ← mul_assoc, hs, one_mul]

/-- Absolute convergence of the joint sum gives summability of the
resulting tested marked kernels over their outside configurations. -/
theorem jetWick_marked_coordinates_summable_lowForm
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) {R : ℝ}
    {Z A : Type*} (d : ℕ)
    (e : A ≃ Z × ((Fin (d + 2) → JetLeg) × (Fin (d + 2) → ℤ × ℤ)))
    (c : Z → ℂ) (φ : Z → JetLowFamily R (d + 2)) (F : A → ℂ)
    (hF : ∀ z w x, F (e.symm (z, w, x)) =
      c z * (K.value (d + 2) w x * ∏ j, (φ z).jetValue j (w j) (x j)))
    (h : Summable (fun v => ‖F v‖)) :
    Summable (fun z => ‖c z * K.lowForm d (φ z)‖) := by
  let B := (Fin (d + 2) → JetLeg) × (Fin (d + 2) → ℤ × ℤ)
  let J (v : Z × B) :=
    c v.1 * (K.value (d + 2) v.2.1 v.2.2 * ∏ j, (φ v.1).jetValue j (v.2.1 j) (v.2.2 j))
  have hJ : Summable (fun v => ‖J v‖) :=
    (h.comp_injective e.symm.injective).congr (fun v => congrArg norm (hF v.1 v.2.1 v.2.2))
  let f : ℂ := (Nat.factorial (d + 2) : ℂ)⁻¹
  apply (hJ.prod.mul_left ‖f‖).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro z
  have hz := hJ.of_norm.prod_factor z
  have he : f * (∑' b : B, J (z, b)) = c z * K.lowForm d (φ z) := by
    rw [hz.tsum_prod, tsum_fintype]
    simp only [J, JetKernel.lowForm, tsum_mul_left, ← Finset.mul_sum]
    dsimp [f]
    ring
  rw [← he, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hJ.prod_factor z)) (norm_nonneg _)

end TiltedIsing.Impl.RG
