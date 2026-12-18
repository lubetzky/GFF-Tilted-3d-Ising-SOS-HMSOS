-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
import Mathlib.Analysis.PSeries

/-!
# Smooth edge source

Formalization of `eq:smooth-edge-source`, §5.7.3 [`sec:height-gaussianity`]. The edge
indicators are represented by Boolean occupancy values and the face densities by a three-vector.
-/

@[expose] public section

namespace TiltedIsing.Impl.Height

abbrev EdgeSourcePlane := EuclideanSpace ℝ (Fin 2)
abbrev EdgeSourceProfiles := ℕ+ → Fin 3 → SchwartzMap EdgeSourcePlane ℝ
abbrev EdgeSourceIndicators := ℤ × ℤ → Fin 3 → Bool

/-- The real point `x/k` at which the scale-`k` profile is evaluated. -/
noncomputable def edgeSourcePoint (k : ℕ+) (x : ℤ × ℤ) : EdgeSourcePlane :=
  WithLp.toLp 2 (fun i =>
    if i.val = 0 then (x.1 : ℝ) / ((k : ℕ) : ℝ)
    else (x.2 : ℝ) / ((k : ℕ) : ℝ))

/-- The coefficient `A_k(x,r) = k⁻¹ a_{k,r}(x/k)` in eq. (5.78) [`eq:smooth-edge-source`]. -/
noncomputable def smoothEdgeAmplitude (a : EdgeSourceProfiles) (k : ℕ+)
    (x : ℤ × ℤ) (r : Fin 3) : ℝ :=
  (((k : ℕ) : ℝ)⁻¹) * a k r (edgeSourcePoint k x)

/-- The source `T_k = ∑_{x,r} A_k(x,r)(n_r(x)-ρ_r)` in eq. (5.78) [`eq:smooth-edge-source`], using the unrestricted
sum notation whose absolute convergence is asserted immediately afterward in the source. -/
noncomputable def smoothEdgeObservable (a : EdgeSourceProfiles) (n : EdgeSourceIndicators)
    (ρ : Fin 3 → ℝ) (k : ℕ+) : ℝ :=
  ∑' z : (ℤ × ℤ) × Fin 3,
    smoothEdgeAmplitude a k z.1 z.2 *
      ((if n z.1 z.2 then (1 : ℝ) else 0) - ρ z.2)

private noncomputable def edgeSourceOneDimWeight (z : ℤ) : ℝ :=
  1 / (1 + |(z : ℝ)|) ^ 2

private theorem edgeSourceOneDimWeight_summable :
    Summable edgeSourceOneDimWeight := by
  have hp : Summable (fun z : ℤ => 1 / (z : ℝ) ^ 2) :=
    (Real.summable_one_div_int_pow).2 (by norm_num)
  have hspike : Summable (fun z : ℤ => if z = 0 then (1 : ℝ) else 0) := by
    apply summable_of_hasFiniteSupport
    exact (Set.finite_singleton (0 : ℤ)).subset (by
      intro z hz
      by_contra hne
      simp at hz
      exact hne (by simp [hz]))
  have hmajor : Summable (fun z : ℤ => 1 / (z : ℝ) ^ 2 +
      if z = 0 then (1 : ℝ) else 0) := hp.add hspike
  apply hmajor.of_nonneg_of_le
  · intro z
    unfold edgeSourceOneDimWeight
    positivity
  · intro z
    by_cases hz : z = 0
    · simp [hz, edgeSourceOneDimWeight]
    · have habs : 1 ≤ |(z : ℝ)| := by
        exact_mod_cast Int.one_le_abs hz
      have hden : (z : ℝ) ^ 2 ≤ (1 + |(z : ℝ)|) ^ 2 := by
        nlinarith [abs_nonneg (z : ℝ), sq_abs (z : ℝ)]
      have hsq : 0 < (z : ℝ) ^ 2 := by
        have hzreal : (z : ℝ) ≠ 0 := by exact_mod_cast hz
        rw [← sq_abs]
        exact sq_pos_of_pos (abs_pos.mpr hzreal)
      have hrecip := one_div_le_one_div_of_le hsq hden
      change 1 / (1 + |(z : ℝ)|) ^ 2 ≤
        1 / (z : ℝ) ^ 2 + if z = 0 then (1 : ℝ) else 0
      simpa [hz, one_div] using hrecip

private noncomputable def edgeSourcePlaneLatticeWeight (x : ℤ × ℤ) : ℝ :=
  edgeSourceOneDimWeight x.1 * edgeSourceOneDimWeight x.2

private theorem edgeSourceOneDimWeight_nonneg (z : ℤ) : 0 ≤ edgeSourceOneDimWeight z := by
  unfold edgeSourceOneDimWeight
  positivity

private theorem edgeSourcePlaneLatticeWeight_nonneg (x : ℤ × ℤ) :
    0 ≤ edgeSourcePlaneLatticeWeight x :=
  mul_nonneg (edgeSourceOneDimWeight_nonneg x.1) (edgeSourceOneDimWeight_nonneg x.2)

private theorem edgeSourcePlaneLatticeWeight_summable :
    Summable edgeSourcePlaneLatticeWeight := by
  exact edgeSourceOneDimWeight_summable.mul_of_nonneg edgeSourceOneDimWeight_summable
    edgeSourceOneDimWeight_nonneg edgeSourceOneDimWeight_nonneg

private theorem edgeSourcePlaneLatticeWeight_product_summable :
    Summable (fun z : (ℤ × ℤ) × Fin 3 => edgeSourcePlaneLatticeWeight z.1) := by
  have hfin : Summable (fun _ : Fin 3 => (1 : ℝ)) := Summable.of_finite
  have h := edgeSourcePlaneLatticeWeight_summable.mul_of_nonneg hfin
    edgeSourcePlaneLatticeWeight_nonneg (fun _ => by norm_num)
  simpa [edgeSourcePlaneLatticeWeight] using h

private theorem edgeSourceIicNonempty : (Finset.Iic (4, 0)).Nonempty := by
  exact ⟨(0, 0), by simp⟩

private noncomputable def edgeSourceSchwartzBound (f : SchwartzMap EdgeSourcePlane ℝ) : ℝ :=
  2 ^ 4 * ((Finset.Iic (4, 0)).sup
    (fun m => SchwartzMap.seminorm ℝ m.1 m.2)) f

private theorem edgeSourceSchwartzBound_nonneg (f : SchwartzMap EdgeSourcePlane ℝ) :
    0 ≤ edgeSourceSchwartzBound f := by
  apply mul_nonneg (by positivity)
  let q : ℕ × ℕ → Seminorm ℝ (SchwartzMap EdgeSourcePlane ℝ) :=
    fun m => SchwartzMap.seminorm ℝ m.1 m.2
  have h : q (0, 0) ≤ (Finset.Iic (4, 0)).sup q :=
    Finset.le_sup (f := q) (by simp : (0, 0) ∈ Finset.Iic (4, 0))
  have happly : q (0, 0) f ≤ ((Finset.Iic (4, 0)).sup q) f :=
    (Seminorm.le_def.1 h) f
  exact le_trans (apply_nonneg (q (0, 0)) f) happly

private theorem edgeSourceSchwartz_sample_bound (f : SchwartzMap EdgeSourcePlane ℝ)
    (k : ℕ+) (x : ℤ × ℤ) :
    ‖f (edgeSourcePoint k x)‖ ≤
      edgeSourceSchwartzBound f * ((k : ℕ) : ℝ) ^ 4 *
        edgeSourcePlaneLatticeWeight x := by
  let K : ℝ := (k : ℕ)
  let u : EdgeSourcePlane := edgeSourcePoint k x
  let D₁ : ℝ := 1 + |(x.1 : ℝ)|
  let D₂ : ℝ := 1 + |(x.2 : ℝ)|
  let V : ℝ := (1 + ‖u‖) ^ 4
  let D : ℝ := D₁ ^ 2 * D₂ ^ 2
  have hKpos : 0 < K := by dsimp [K]; positivity
  have hKone : 1 ≤ K := by dsimp [K]; exact_mod_cast k.property
  have hdecay : V * ‖f u‖ ≤ edgeSourceSchwartzBound f := by
    dsimp [V, u, edgeSourceSchwartzBound]
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
      (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (k := 4) (n := 0)
        (m := (4, 0)) le_rfl le_rfl f (edgeSourcePoint k x))
  have hu₁ : |(x.1 : ℝ)| ≤ K * ‖u‖ := by
    have hc := PiLp.norm_apply_le u 0
    have heq : u 0 = (x.1 : ℝ) / K := by simp [u, edgeSourcePoint, K]
    rw [heq, Real.norm_eq_abs, abs_div, abs_of_pos hKpos] at hc
    simpa [mul_comm] using (div_le_iff₀ hKpos).1 hc
  have hu₂ : |(x.2 : ℝ)| ≤ K * ‖u‖ := by
    have hc := PiLp.norm_apply_le u 1
    have heq : u 1 = (x.2 : ℝ) / K := by simp [u, edgeSourcePoint, K]
    rw [heq, Real.norm_eq_abs, abs_div, abs_of_pos hKpos] at hc
    simpa [mul_comm] using (div_le_iff₀ hKpos).1 hc
  have hD₁ : D₁ ≤ K * (1 + ‖u‖) := by
    dsimp [D₁]
    nlinarith [abs_nonneg (x.1 : ℝ), norm_nonneg u]
  have hD₂ : D₂ ≤ K * (1 + ‖u‖) := by
    dsimp [D₂]
    nlinarith [abs_nonneg (x.2 : ℝ), norm_nonneg u]
  have hD₁pos : 0 < D₁ := by dsimp [D₁]; positivity
  have hD₂pos : 0 < D₂ := by dsimp [D₂]; positivity
  have hVpos : 0 < V := by dsimp [V]; positivity
  have hDscale : D ≤ K ^ 4 * V := by
    dsimp [D, D₁, D₂, V]
    have h₁ := (sq_le_sq₀ (by positivity : 0 ≤ 1 + |(x.1 : ℝ)|)
      (by positivity : 0 ≤ K * (1 + ‖u‖))).2 hD₁
    have h₂ := (sq_le_sq₀ (by positivity : 0 ≤ 1 + |(x.2 : ℝ)|)
      (by positivity : 0 ≤ K * (1 + ‖u‖))).2 hD₂
    calc
      (1 + |(x.1 : ℝ)|) ^ 2 * (1 + |(x.2 : ℝ)|) ^ 2 ≤
          (K * (1 + ‖u‖)) ^ 4 := by
            nlinarith [mul_le_mul h₁ h₂ (sq_nonneg (1 + |(x.2 : ℝ)|))
              (sq_nonneg (K * (1 + ‖u‖)))]
      _ = K ^ 4 * (1 + ‖u‖) ^ 4 := by ring
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hK4pos : 0 < K ^ 4 := by positivity
  have hDdiv : D / K ^ 4 ≤ V :=
    (div_le_iff₀ hK4pos).2 (by simpa [mul_comm] using hDscale)
  have hinv : V⁻¹ ≤ K ^ 4 * D⁻¹ := by
    calc
      V⁻¹ ≤ (D / K ^ 4)⁻¹ := by
        simpa [one_div] using
          (one_div_le_one_div_of_le (div_pos hDpos hK4pos) hDdiv)
      _ = K ^ 4 * D⁻¹ := by field_simp
  have hprofile : ‖f u‖ ≤ edgeSourceSchwartzBound f * V⁻¹ := by
    apply (le_div_iff₀ hVpos).2
    simpa [div_eq_mul_inv, mul_comm] using hdecay
  have hweight : D⁻¹ = edgeSourcePlaneLatticeWeight x := by
    dsimp [D, D₁, D₂, edgeSourcePlaneLatticeWeight, edgeSourceOneDimWeight]
    field_simp
  calc
    ‖f u‖ ≤ edgeSourceSchwartzBound f * V⁻¹ := hprofile
    _ ≤ edgeSourceSchwartzBound f * (K ^ 4 * D⁻¹) :=
      mul_le_mul_of_nonneg_left hinv (edgeSourceSchwartzBound_nonneg f)
    _ = edgeSourceSchwartzBound f * K ^ 4 * edgeSourcePlaneLatticeWeight x := by
      rw [hweight]
      ring

private theorem smoothEdgeTerm_abs_summable (a : EdgeSourceProfiles)
    (n : EdgeSourceIndicators) (ρ : Fin 3 → ℝ) (k : ℕ+) :
    Summable (fun z : (ℤ × ℤ) × Fin 3 =>
      ‖smoothEdgeAmplitude a k z.1 z.2 *
        ((if n z.1 z.2 then (1 : ℝ) else 0) - ρ z.2)‖) := by
  let C : ℝ := (Finset.univ : Finset (Fin 3)).sup' (by simp)
    (fun r => (1 + |ρ r|) * edgeSourceSchwartzBound (a k r) *
      (((k : ℕ) : ℝ) ^ 4))
  have hC : 0 ≤ C := by
    dsimp [C]
    have h := Finset.le_sup' (f := fun r => (1 + |ρ r|) *
      edgeSourceSchwartzBound (a k r) * (((k : ℕ) : ℝ) ^ 4)) (Finset.mem_univ 0)
    have h0 : 0 ≤ (1 + |ρ 0|) * edgeSourceSchwartzBound (a k 0) *
        (((k : ℕ) : ℝ) ^ 4) := by
      positivity [edgeSourceSchwartzBound_nonneg (a k 0)]
    exact le_trans h0 h
  have hmajor := edgeSourcePlaneLatticeWeight_product_summable.mul_left C
  apply hmajor.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro z
  let x := z.1
  let r := z.2
  have hsup : (1 + |ρ r|) * edgeSourceSchwartzBound (a k r) *
      (((k : ℕ) : ℝ) ^ 4) ≤ C := by
    dsimp [C]
    exact Finset.le_sup' (f := fun r => (1 + |ρ r|) *
      edgeSourceSchwartzBound (a k r) * (((k : ℕ) : ℝ) ^ 4)) (Finset.mem_univ r)
  have hbool : |((if n x r then (1 : ℝ) else 0) - ρ r)| ≤ 1 + |ρ r| := by
    calc
      |((if n x r then (1 : ℝ) else 0) - ρ r)| ≤
          |(if n x r then (1 : ℝ) else 0)| + |ρ r| := abs_sub _ _
      _ ≤ 1 + |ρ r| := by by_cases h : n x r <;> simp [h]
  have hK : (1 : ℝ) ≤ ((k : ℕ) : ℝ) := by exact_mod_cast k.property
  have hKinverse : |(((k : ℕ) : ℝ)⁻¹)| ≤ 1 := by
    rw [abs_of_pos (inv_pos.mpr (by positivity))]
    exact inv_le_one_of_one_le₀ hK
  have hprofile := edgeSourceSchwartz_sample_bound (a k r) k x
  have hprofileAbs : |a k r (edgeSourcePoint k x)| ≤
      edgeSourceSchwartzBound (a k r) * (((k : ℕ) : ℝ) ^ 4) *
        edgeSourcePlaneLatticeWeight x := by
    simpa [Real.norm_eq_abs] using hprofile
  have hprofileBoundNonneg : 0 ≤ edgeSourceSchwartzBound (a k r) *
      (((k : ℕ) : ℝ) ^ 4) * edgeSourcePlaneLatticeWeight x := by
    exact mul_nonneg (mul_nonneg (edgeSourceSchwartzBound_nonneg (a k r)) (by positivity))
      (edgeSourcePlaneLatticeWeight_nonneg x)
  have hterm : ‖smoothEdgeAmplitude a k x r *
      ((if n x r then (1 : ℝ) else 0) - ρ r)‖ ≤
        C * edgeSourcePlaneLatticeWeight x := by
    rw [norm_mul, Real.norm_eq_abs]
    unfold smoothEdgeAmplitude
    have hamp : |(((k : ℕ) : ℝ)⁻¹)| * |a k r (edgeSourcePoint k x)| ≤
        edgeSourceSchwartzBound (a k r) * (((k : ℕ) : ℝ) ^ 4) *
          edgeSourcePlaneLatticeWeight x := by
      calc
        |(((k : ℕ) : ℝ)⁻¹)| * |a k r (edgeSourcePoint k x)| ≤
            1 * (edgeSourceSchwartzBound (a k r) * (((k : ℕ) : ℝ) ^ 4) *
              edgeSourcePlaneLatticeWeight x) :=
          mul_le_mul hKinverse hprofileAbs (abs_nonneg _) (by positivity)
        _ = edgeSourceSchwartzBound (a k r) * (((k : ℕ) : ℝ) ^ 4) *
            edgeSourcePlaneLatticeWeight x := by ring
    calc
      |(((k : ℕ) : ℝ)⁻¹ * a k r (edgeSourcePoint k x))| *
          |((if n x r then (1 : ℝ) else 0) - ρ r)| ≤
        edgeSourceSchwartzBound (a k r) * (((k : ℕ) : ℝ) ^ 4) *
          edgeSourcePlaneLatticeWeight x * (1 + |ρ r|) := by
            rw [abs_mul]
            exact mul_le_mul hamp hbool (abs_nonneg _) hprofileBoundNonneg
      _ ≤ C * edgeSourcePlaneLatticeWeight x := by
        have hw0 := edgeSourcePlaneLatticeWeight_nonneg x
        calc
          edgeSourceSchwartzBound (a k r) * (((k : ℕ) : ℝ) ^ 4) *
              edgeSourcePlaneLatticeWeight x * (1 + |ρ r|) =
              ((1 + |ρ r|) * edgeSourceSchwartzBound (a k r) *
                (((k : ℕ) : ℝ) ^ 4)) * edgeSourcePlaneLatticeWeight x := by ring
          _ ≤ C * edgeSourcePlaneLatticeWeight x :=
            mul_le_mul_of_nonneg_right hsup hw0
  simpa [x, r] using hterm

/-- The defining equations for the smooth edge source and its centered observable
(eq. (5.78) [`eq:smooth-edge-source`]). -/
theorem smooth_edge_source_equations (a : EdgeSourceProfiles)
    (n : EdgeSourceIndicators) (ρ : Fin 3 → ℝ) :
    (∀ k : ℕ+,
      Summable (fun z : (ℤ × ℤ) × Fin 3 =>
        ‖smoothEdgeAmplitude a k z.1 z.2 *
          ((if n z.1 z.2 then (1 : ℝ) else 0) - ρ z.2)‖)) ∧
    (∀ k : ℕ+, ∀ x : ℤ × ℤ, ∀ r : Fin 3,
      smoothEdgeAmplitude a k x r =
        (((k : ℕ) : ℝ)⁻¹) * a k r (edgeSourcePoint k x)) ∧
    (∀ k : ℕ+,
      smoothEdgeObservable a n ρ k =
        ∑' z : (ℤ × ℤ) × Fin 3,
          smoothEdgeAmplitude a k z.1 z.2 *
            ((if n z.1 z.2 then (1 : ℝ) else 0) - ρ z.2)) := by
  exact ⟨smoothEdgeTerm_abs_summable a n ρ,
    fun _ _ _ => rfl, fun _ => rfl⟩

end TiltedIsing.Impl.Height

end
