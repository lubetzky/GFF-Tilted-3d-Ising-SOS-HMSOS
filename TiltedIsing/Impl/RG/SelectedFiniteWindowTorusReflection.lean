-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowBareReflectionMeasure
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliarySeedReflection
import TiltedIsing.Impl.RG.SelectedFiniteWindowBareReflectionDensity
import TiltedIsing.Impl.RG.SelectedFiniteWindowDensityImage
import all TiltedIsing.Impl.RG.FiniteWindowLiftProofs
import all TiltedIsing.Impl.RG.ReferenceUVTorusDilationMeasure

/-! # Alternating projection of the reflected ordinary torus coefficients -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

private noncomputable def reflectedSlots {f : ℕ} (p : Equiv.Perm (Fin f)) : Equiv.Perm (Slots f 0) :=
  p.sumCongr (Equiv.refl (Fin 0))

/-- The signed logarithm identity on exchanged selections suffices for
the reflected torus coefficient after the actual alternating projection.
The retained permutation can depend on the selected subset. -/
theorem finiteWindowLift_ordinary_torus_reflect_of_selectedDensity
    (w : Window) (hL : 1 ≤ w.L) (n : ℕ) {f : ℕ} (β : Fin f → Bool × Bool) (j : Slots f 0)
    (hDensity : ∀ (s : {s // s ∈ referenceUV_bareSelections (n+1) 0 f}),
      let s' := finiteWindow_bareReflectionSelection (n+1) f s
      ∃ p : Equiv.Perm (Fin f),
      (∀ i, referenceUV_bareRetainedSlot s' (p i) =
        finiteWindow_bareChiralitySwapSlots (n+1) (referenceUV_bareRetainedSlot s i)) ∧
      ∀ (k : Slots f 0) (x : ReferenceUVBarePositions (n+1) 0),
        let a := referenceUV_bareSelectedCoefficient w.L (referenceUV_gaussianTorusPotential w.L)
          Fin.elim0 s k
        let b := referenceUV_bareSelectedCoefficient w.L (referenceUV_gaussianTorusPotential w.L)
          Fin.elim0 s' ((p.sumCongr (Equiv.refl (Fin 0))) k)
        b.bandLogDensity (fun ω y => -nativeLine w ω y)
            (fun i => x ((finiteWindow_bareChiralitySwapSites (n+1)).symm i)) =
          (p.sign : ℂ) * a.bandLogDensity (fun ω y => -nativeLine w (!ω) y) x) :
    ((lift w (n+1) Fin.elim0 β j).torus).map (fun x i => ((x i).1,-(x i).2)) =
      (lift w (n+1) Fin.elim0 (fun i => (!(β i).1,(β i).2)) j).torus := by
  classical
  let r := n+1
  let : Nonempty (Fin (r+0)) := ⟨⟨0, Nat.succ_pos n⟩⟩
  let S := {s // s ∈ referenceUV_bareSelections r 0 f}
  let φ := finiteWindow_bareReflectionSelection r f
  let τ : Bool × Bool → Bool × Bool := fun c => (!c.1,c.2)
  let T : Pos f 0 → Pos f 0 := fun x i => ((x i).1,-(x i).2)
  have hT : Measurable T := Measurable.of_eval fun i =>
    (measurable_fst.prodMk measurable_snd.neg).comp (measurable_pi_apply i)
  let coeff (s : S) (k : Slots f 0) :=
    let a := referenceUV_bareSelectedCoefficient w.L (referenceUV_gaussianTorusPotential w.L)
      Fin.elim0 s k
    (a.measure.withDensity (a.bandLogDensity (fun ω y => -nativeLine w ω y))
      (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_reanchor k ∘ a.positions)
  let word (s : S) := referenceUV_bareRetainedWord Fin.elim0 s
  let term (γ : Fin f → Bool × Bool) (s : S) (p : Equiv.Perm (Fin f)) :=
    if word s ∘ p = γ then
      (p.sign : ℂ) • (coeff s (reflectedSlots p j)).map (fun x => x ∘ reflectedSlots p)
    else 0
  let a : ℂ := (f.factorial : ℂ)⁻¹ * (r.factorial : ℂ)⁻¹
  have hExpand (γ : Fin f → Bool × Bool) :
      (lift w r Fin.elim0 γ j).torus = a • ∑ s : S, ∑ p, term γ s p := by
    have hPin (χ : Fin 0 → Bool) (b : Fin f → Bool × Bool) (k : Slots f 0) :
        referenceUV_wrappedCoefficientReanchor w.L k (ordered w r χ b k) = ordered w r χ b k :=
      ordered_wrapReanchor_of_vertices w r χ b k k hL
    letI : Unique (Equiv.Perm (Fin 0)) :=
      ⟨⟨Equiv.refl _⟩, fun e => Equiv.ext fun i => Fin.elim0 i⟩
    have hEmpty : Fin.elim0 ∘ (Equiv.refl (Fin 0)).symm = (Fin.elim0 : Fin 0 → Bool) :=
      funext fun i => Fin.elim0 i
    have hOrdered (b : Fin f → Bool × Bool) (k : Slots f 0) :
        ordered w r Fin.elim0 b k =
          (r.factorial : ℂ)⁻¹ • ∑ s : S, if word s = b then coeff s k else 0 := by
      have hCoeff (s : S) :
          coeff s k =
            let A := referenceUV_bareSelectedCoefficient w.L (referenceUV_gaussianTorusPotential w.L)
              Fin.elim0 s k
            (A.measure.withDensity (nativeWindowSelectionDensity w r Fin.elim0 s k)
              (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_reanchor k ∘ A.positions) := by
        let A := referenceUV_bareSelectedCoefficient w.L (referenceUV_gaussianTorusPotential w.L)
          Fin.elim0 s k
        have hLog : A.bandLogDensity (fun ω y => -nativeLine w ω y) =
            nativeWindowSelectionDensity w r Fin.elim0 s k := by
          funext x
          simp only [A, ReferenceUVSelectedCoefficient.bandLogDensity, nativeWindowSelectionDensity,
            referenceUV_bandOccurrenceCovariance, neg_neg, Fintype.card_fin]
        exact congrArg (fun D => (A.measure.withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map
          (referenceUV_reanchor k ∘ A.positions)) hLog
      simp only [ordered, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, one_div,
        Finset.sum_filter, hCoeff, word]
      rfl
    have hRow (p : Equiv.Perm (Fin f)) :
        (p.sign : ℂ) • (ordered w r Fin.elim0 (γ ∘ p.symm) (reflectedSlots p j)).map
          (fun x => x ∘ reflectedSlots p) =
        (r.factorial : ℂ)⁻¹ • ∑ s : S, term γ s p := by
      rw [hOrdered, VectorMeasure.map_smul, smul_comm, vmap_sum, Finset.smul_sum]
      apply congrArg ((r.factorial : ℂ)⁻¹ • ·)
      apply Finset.sum_congr rfl
      intro s _
      have hEq : word s = γ ∘ p.symm ↔ word s ∘ p = γ := by
        constructor
        · intro h
          rw [h]
          exact funext fun i => congrArg γ (p.symm_apply_apply i)
        · intro h
          funext i
          have hi := congrFun h (p.symm i)
          simpa only [Function.comp_apply, p.apply_symm_apply] using hi
      by_cases hh : word s ∘ p = γ
      · rw [if_pos (hEq.mpr hh)]
        unfold term
        rw [if_pos hh]
      · rw [if_neg (fun h => hh (hEq.mp h))]
        unfold term
        rw [if_neg hh, VectorMeasure.map_zero, smul_zero]
    simp only [lift, referenceUV_symmetrizeCoefficient, hPin, Fintype.sum_unique,
      hEmpty, Nat.factorial_zero, Nat.cast_one, mul_one, default]
    change (f.factorial : ℂ)⁻¹ • (∑ p : Equiv.Perm (Fin f),
      (p.sign : ℂ) • (ordered w r Fin.elim0 (γ ∘ p.symm) (reflectedSlots p j)).map
        (fun x => x ∘ reflectedSlots p)) = _
    simp_rw [hRow]
    rw [← Finset.smul_sum, smul_smul, Finset.sum_comm]
  rw [hExpand, hExpand, VectorMeasure.map_smul, vmap_sum]
  apply congrArg (a • ·)
  change (∑ s : S, (∑ p, term β s p).map T) = ∑ s : S, ∑ p, term (τ ∘ β) s p
  rw [← Equiv.sum_comp φ (fun s => ∑ p, term (τ ∘ β) s p)]
  apply Finset.sum_congr rfl
  intro s _
  obtain ⟨u, hSlots, hLocal⟩ := hDensity s
  let P : Equiv.Perm (Fin f) → Equiv.Perm (Fin f) := fun p => u * p
  rw [vmap_sum, ← Equiv.sum_comp (Equiv.mulLeft u) (term (τ ∘ β) (φ s))]
  apply Finset.sum_congr rfl
  intro p _
  have hw (i : Fin f) : word (φ s) (u i) = τ (word s i) := by
    have hLabels := finiteWindow_bareChiralitySwapSlots_labels (referenceUV_bareRetainedSlot s i)
    unfold word τ referenceUV_bareRetainedWord
    dsimp only
    rw [hSlots]
    exact Prod.ext hLabels.2.2 (congrArg (fun n : ℕ => decide (n = 0)) hLabels.2.1)
  have hTest : word s ∘ p = β ↔ word (φ s) ∘ P p = τ ∘ β := by
    have hComp : word (φ s) ∘ P p = τ ∘ (word s ∘ p) :=
      funext fun i => hw (p i)
    rw [hComp]
    constructor
    · intro h
      rw [h]
    · intro h
      funext i
      have h' := congrArg τ (congrFun h i)
      simpa [τ, Function.comp_apply] using h'
  change (term β s p).map T = term (τ ∘ β) (φ s) (P p)
  by_cases ht : word s ∘ p = β
  swap
  · simp [term, ht, (not_congr hTest).1 ht]
  simp only [term, ht, hTest.mp ht, if_true, VectorMeasure.map_smul]
  let e := reflectedSlots p
  let d := reflectedSlots u
  let R : Pos f 0 → Pos f 0 := fun x => x ∘ e
  let D : Pos f 0 → Pos f 0 := fun x => x ∘ d
  have hR : Measurable R := Measurable.of_eval fun i => measurable_pi_apply (e i)
  have hD : Measurable D := Measurable.of_eval fun i => measurable_pi_apply (d i)
  have hM : (u.sign : ℂ) • (coeff s (e j)).map T =
      (coeff (φ s) (d (e j))).map D :=
    finiteWindow_nativeSelectedCoefficient_reflect_of_density w hL s u hSlots (e j) (hLocal (e j))
  have hComp : reflectedSlots (P p) = e.trans d := by
    ext i
    rcases i with i | i
    · rfl
    · exact Fin.elim0 i
  have hS : (u.sign : ℂ)*(u.sign : ℂ) = 1 := by
    rcases Int.units_eq_one_or u.sign with hu | hu <;> simp [hu]
  change (p.sign : ℂ) • (((coeff s (e j)).map R).map T) =
    ((P p).sign : ℂ) • (coeff (φ s) (reflectedSlots (P p) j)).map
      (fun x => x ∘ reflectedSlots (P p))
  rw [hComp]
  change (p.sign : ℂ) • (((coeff s (e j)).map R).map T) =
    ((P p).sign : ℂ) • (coeff (φ s) (d (e j))).map (R ∘ D)
  rw [vmap_map _ hR hT, show T ∘ R = R ∘ T from rfl, ← vmap_map _ hT hR,
    ← vmap_map _ hD hR, ← hM, VectorMeasure.map_smul, smul_smul]
  have hPhase : ((P p).sign : ℂ) * (u.sign : ℂ) = (p.sign : ℂ) := by
    simp only [P, map_mul, Units.val_mul, Int.cast_mul]
    calc
      _ = (p.sign : ℂ) * ((u.sign : ℂ)*(u.sign : ℂ)) := by ring
      _ = _ := by rw [hS, mul_one]
  rw [hPhase]

/-- The signed ordinary auxiliary torus coefficient is equivariant
under second-coordinate reflection and simultaneous chirality exchange. -/
theorem finiteWindowLift_ordinary_torus_secondReflection
    (w : Window) (hL : 1 ≤ w.L) (n : ℕ) {f : ℕ} (β : Fin f → Bool × Bool) (j : Slots f 0) :
    ((lift w (n+1) Fin.elim0 β j).torus).map (fun x i => ((x i).1,-(x i).2)) =
      (lift w (n+1) Fin.elim0 (fun i => (!(β i).1,(β i).2)) j).torus := by
  let : Nonempty (Fin (n+1+0)) := ⟨⟨0,Nat.succ_pos n⟩⟩
  exact finiteWindowLift_ordinary_torus_reflect_of_selectedDensity w hL n β j
    (finiteWindow_bareReflection_selectedDensity w)

/-- The actual auxiliary seed has the chirality-exchanging reflection
required by the grouped plane slope cancellation. -/
theorem finiteWindowAuxiliarySeed_reflection (w : Window) (hL : 1 ≤ w.L)
    (g B : ℝ) (hB : 0 < B) :
    TiltedIsing.Impl.Reference.Packet7R1.nativeChiralReflectionAction
      (TiltedIsing.Impl.Reference.Packet7R1.packet7InitialRadius_pos w.D) hB
      (seed w g B) = seed w g B :=
  finiteWindowAuxiliarySeed_reflection_of_torusMap w hL g B hB
    (finiteWindowLift_ordinary_torus_secondReflection w hL)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
