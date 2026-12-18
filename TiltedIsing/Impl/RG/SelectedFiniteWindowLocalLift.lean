-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowLiftMinimizerBound
import all TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledContactSigns
import all TiltedIsing.Impl.RG.SelectedFiniteWindowLiftRelabel
import all TiltedIsing.Impl.RG.FiniteWindowLiftMajorant

/-! # Exact locality of the signed minimizing lift -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1

/-- On a sufficiently small pinned box, every minimizing image is zero.
The required period grows polynomially with the slot count. -/
theorem finiteWindowBest_eq_singleton_zero_of_box
    {f m : ℕ} (L : ℝ) (hL : 0 < L) (o : Slots f m) (x : Pos f m)
    (b : ℝ) (hb : 0 ≤ b) (hx : ∀ l, ‖x l‖ ≤ b)
    (hGap : (4 * (f + m : ℝ)^2 + 2) * b < L) :
    best L o x = {0} := by
  classical
  have hUnique (a : Slots f m → ℤ × ℤ) (ha : a ∈ best L o x) : a = 0 := by
    have ho := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
    funext i
    change a i = 0
    by_contra hi
    have hImage := period_le_norm_nonzero_image L hL (a i) hi
    have hD := finiteWindowBest_displacement_le_of_wrappedRadius L o i o x b hb hx a ha
    have hEq : referenceUV_imageDisplacement L (a i) =
        (moved L a x i - moved L a x o) - (x i - x o) := by
      simp only [moved, ho, referenceUV_imageDisplacement, Prod.fst_zero, Prod.snd_zero,
        Int.cast_zero, mul_zero, Prod.mk_zero_zero, add_zero]
      abel
    rw [hEq] at hImage
    have hMass := (norm_sub_le _ _).trans (add_le_add hD ((norm_sub_le _ _).trans
      (add_le_add (hx i) (hx o))))
    nlinarith only [hImage.trans hMass, hGap]
  ext a
  constructor
  · exact fun ha => Finset.mem_singleton.mpr (hUnique a ha)
  · intro ha
    obtain ⟨d,hd⟩ := best_nonempty L o x
    rw [hUnique d hd] at hd
    rwa [Finset.mem_singleton.mp ha]

/-- A coefficient supported in a box where the minimizing assignment is
zero is reproduced as a signed measure by the declared tree lift. -/
theorem finiteWindowTreeLift_eq_self_of_box
    {f m : ℕ} (L : ℝ) (hL : 0 < L) (o : Slots f m) (μ : VM f m)
    [IsFiniteMeasure μ.variation] (b : ℝ) (hb : 0 ≤ b)
    (hGap : (4 * (f + m : ℝ)^2 + 2) * b < L)
    (hBox : ∀ᵐ x ∂μ.variation, ∀ l, ‖x l‖ ≤ b) :
    treeLift L o μ = μ := by
  classical
  let B := ContinuousLinearMap.mul ℝ ℂ
  let I := images o
  let dens (a : Slots f m → ℤ × ℤ) (x : Pos f m) :=
    if a ∈ best L o x then referenceUV_liftSign a / ((best L o x).card : ℂ) else 0
  have hD (a : Slots f m → ℤ × ℤ) :
      μ.withDensity (dens a) B = μ.withDensity (fun _ => if a = 0 then 1 else 0) B := by
    apply VectorMeasure.withDensity_congr
    filter_upwards [hBox] with x hx
    by_cases ha : a = 0
    · subst a
      simp [dens, finiteWindowBest_eq_singleton_zero_of_box L hL o x b hb hx hGap,
        referenceUV_liftSign, referenceDensityTorusImageSign]
    · simp [dens, finiteWindowBest_eq_singleton_zero_of_box L hL o x b hb hx hGap, ha]
  have hZero : (0 : Slots f m → ℤ × ℤ) ∈ I := by
    simp only [I, images, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_product,
      Finset.mem_Icc, Pi.zero_apply, Prod.zero_eq_mk]
    exact ⟨fun _ => by omega,trivial⟩
  change (∑ a ∈ I, (μ.withDensity (dens a) B).map (moved L a)) = μ
  simp only [hD]
  rw [Finset.sum_eq_single_of_mem 0 hZero]
  · simp only [ite_true]
    have hOne : μ.withDensity (fun _ : Pos f m => (1 : ℂ)) B = μ := by
      ext E hE
      rw [VectorMeasure.withDensity_apply (integrable_const 1)]
      simp [B]
    have hMove : moved L (0 : Slots f m → ℤ × ℤ) = id := by
      funext x i
      simp [moved, referenceUV_imageDisplacement]
    rw [hOne, hMove, VectorMeasure.map_id]
  · intro a _ ha
    simp [ha]

private theorem treeLift_add_of_finiteVariation
    {f m : ℕ} (L : ℝ) (o : Slots f m) (ν τ : VM f m)
    [IsFiniteMeasure ν.variation] [IsFiniteMeasure τ.variation] :
    treeLift L o (ν + τ) = treeLift L o ν + treeLift L o τ := by
  classical
  let H (i : Bool) := if i then ν else τ
  have hH (i : Bool) : IsFiniteMeasure (H i).variation := by
    cases i
    · change IsFiniteMeasure τ.variation
      infer_instance
    · change IsFiniteMeasure ν.variation
      infer_instance
  have h := finiteWindowTreeLift_finsetSum L o (Finset.univ : Finset Bool) H hH
  simpa [H] using h

/-- The minimizing lift changes a signed coefficient by at most twice
its variation outside the box where the image assignment is zero. -/
theorem finiteWindowTreeLift_etvDist_le_boxTail
    {f m : ℕ} (L : ℝ) [Fact (0 < L)] (o : Slots f m) (μ : VM f m)
    [IsFiniteMeasure μ.variation] (b : ℝ) (hb : 0 ≤ b)
    (hGap : (4 * (f + m : ℝ)^2 + 2) * b < L) :
    VectorMeasure.etvDist (treeLift L o μ) μ ≤ 2 * μ.variation {x | ¬ ∀ l, ‖x l‖ ≤ b} := by
  classical
  let S : Set (Pos f m) := {x | ∀ l, ‖x l‖ ≤ b}
  have hS : MeasurableSet S := by
    rw [show S = ⋂ l : Slots f m, {x : Pos f m | ‖x l‖ ≤ b} by ext x; simp [S]]
    exact MeasurableSet.iInter fun l => measurableSet_le
      (measurable_pi_apply l).norm measurable_const
  let ν := μ.restrict S
  let τ := μ.restrict Sᶜ
  let : IsFiniteMeasure ν.variation := by
    rw [show ν = μ.restrict S from rfl, VectorMeasure.variation_restrict hS]
    infer_instance
  let : IsFiniteMeasure τ.variation := by
    rw [show τ = μ.restrict Sᶜ from rfl, VectorMeasure.variation_restrict hS.compl]
    infer_instance
  have hBox : ∀ᵐ x ∂ν.variation, ∀ l, ‖x l‖ ≤ b := by
    rw [show ν = μ.restrict S from rfl, VectorMeasure.variation_restrict hS]
    exact ae_restrict_mem hS
  have hId := finiteWindowTreeLift_eq_self_of_box L Fact.out o ν b hb hGap hBox
  have hSplit : ν + τ = μ := VectorMeasure.restrict_add_restrict_compl hS
  have hDiff : treeLift L o μ - μ = treeLift L o τ + -τ := by
    rw [← hSplit, treeLift_add_of_finiteVariation, hId]
    abel
  have hτ : τ.variation Set.univ = μ.variation Sᶜ := by
    rw [show τ = μ.restrict Sᶜ from rfl, VectorMeasure.variation_restrict hS.compl,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  change VectorMeasure.etvDist (treeLift L o μ) μ ≤ 2 * μ.variation Sᶜ
  rw [VectorMeasure.etvDist, hDiff, two_mul, ← hτ]
  calc
    (treeLift L o τ + -τ).variation Set.univ ≤
        ((treeLift L o τ).variation + (-τ).variation) Set.univ := VectorMeasure.variation_add_le _
    _ = (treeLift L o τ).variation Set.univ + τ.variation Set.univ := by
      rw [Measure.add_apply, VectorMeasure.variation_neg]
    _ ≤ τ.variation Set.univ + τ.variation Set.univ :=
      add_le_add (treeLift_variation_univ_le L o τ) le_rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
