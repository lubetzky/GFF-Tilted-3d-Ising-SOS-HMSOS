-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredTorusGeometry
public import TiltedIsing.Impl.Transfer.WitnessLastModeTorusVolume
public import TiltedIsing.Impl.RG.TorusFatTransformationAreaBridge
public import TiltedIsing.Impl.Lozenge.GeometryTorusCutCoordinates
import all TiltedIsing.Impl.Transfer.DeletedDeterminantNearestModes
import TiltedIsing.Impl.Transfer.WitnessLastModeFieldScale
import Mathlib.Tactic

/-! # Period geometry of the physical shell grid -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge

/-- Direct periods in the same reflected coordinates as the sampled
covariance. The integer map generates the physical grid quotient and its
real extension uses the reflected period matrix (§5.5.2 [`sec:finite-volume-sources`]). -/
@[expose] noncomputable def lastMode_shellPeriodBasis (T : RGTorusShape) :
    InfraredTorusPeriodBasis (torusFirstStepModePeriodLattice T) := by
  let B := rgKasteleynModeBasis T.basis
  let v (x : ℤ × ℤ) := (x.1 * B.a + x.2 * B.b, x.1 * B.c + x.2 * B.d)
  have hmem (z : ℤ × ℤ) : v z ∈ rgPeriodLattice B := by
    have h₀ : (B.a, B.c) ∈ rgPeriodLattice B := AddSubgroup.subset_closure ⟨0, rfl⟩
    have h₁ : (B.b, B.d) ∈ rgPeriodLattice B := AddSubgroup.subset_closure ⟨1, rfl⟩
    change z.1 • (B.a, B.c) + z.2 • (B.b, B.d) ∈ rgPeriodLattice B
    exact (rgPeriodLattice B).add_mem ((rgPeriodLattice B).zsmul_mem h₀ z.1)
      ((rgPeriodLattice B).zsmul_mem h₁ z.2)
  let f : (ℤ × ℤ) →+ rgPeriodLattice B :=
    { toFun := fun z => ⟨v z, hmem z⟩
      map_zero' := Subtype.ext (by simp [v])
      map_add' := fun x y => Subtype.ext (Prod.ext
        (by simp [v, add_mul]; ring) (by simp [v, add_mul]; ring)) }
  have hreal (z : ℤ × ℤ) :
      rgTorusPeriodLinearMap B (realHex z) = realHex (v z) := by
    simp only [rgTorusPeriodLinearMap, realHex, LinearMap.coe_mk, AddHom.coe_mk, v,
      Int.cast_add, Int.cast_mul]
  have hinj : Function.Injective f := by
    intro x y h
    have hxy := congrArg (fun v : rgPeriodLattice B => torusCutCoordinates B (realHex v.val)) h
    change torusCutCoordinates B (realHex (v x)) = torusCutCoordinates B (realHex (v y)) at hxy
    rw [← hreal x, ← hreal y, rgTorusCutCoordinates_periodMap, rgTorusCutCoordinates_periodMap] at hxy
    exact Prod.ext (Int.cast_injective (congrArg Prod.fst hxy))
      (Int.cast_injective (congrArg Prod.snd hxy))
  have hsurj : Function.Surjective f := by
    intro x
    let g := (rgPeriodLattice B).subtype.comp f
    have hle : rgPeriodLattice B ≤ g.range := by
      rw [rgPeriodLattice]
      apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact ⟨(1, 0), by
          change v (1, 0) = _
          simp [v]⟩
      · exact ⟨(0, 1), by
          change v (0, 1) = _
          simp [v]⟩
    obtain ⟨v, hv⟩ := hle x.property
    exact ⟨v, Subtype.ext hv⟩
  let h := rgKasteleynModeBasis_lattice T
  let e : rgPeriodLattice B ≃+ torusFirstStepModePeriodLattice T :=
    { toFun := fun x => ⟨x.val, h ▸ x.property⟩
      invFun := fun x => ⟨x.val, h.symm ▸ x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  refine ⟨(AddEquiv.ofBijective f ⟨hinj, hsurj⟩).trans e, rgTorusPeriodEquiv B, ?_⟩
  intro z
  exact hreal z

private theorem lastMode_shellPeriodBasis_linear (T : RGTorusShape) (u : ℝ × ℝ) :
    (lastMode_shellPeriodBasis T).linear u = rgTorusPeriodLinearMap (rgKasteleynModeBasis T.basis) u := rfl

/-- The bounded-shape hypothesis controls the full real period map of the
physical grid, with one lower constant for the family (Definition 4.3 [`def:rg-admissible`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_shellPeriodBasis_lower (T : RGTorusShape) {H : ℝ} (hH : 0 < H)
    (hshape : rgTorusShapeNorm T ≤ H) (u : ℝ × ℝ) :
    (4 * H)⁻¹ * (T.scale : ℝ) * momentumNorm u ≤
      momentumNorm ((lastMode_shellPeriodBasis T).linear u) := by
  let T' := rgKasteleynModeTorus T
  let N : ℝ := T.scale
  have hN : 0 < N := by dsimp [N]; positivity
  have hshape' : rgTorusShapeNorm T' ≤ H := by
    simpa only [T', rgKasteleynModeTorus_shapeNorm] using hshape
  obtain ⟨ha, hb, hc, hd⟩ := rgPeriodBasis_inverse_entry_bounds T' hshape'
  change |T'.basis.i₁₁| ≤ H / N at ha
  change |T'.basis.i₁₂| ≤ H / N at hb
  change |T'.basis.i₂₁| ≤ H / N at hc
  change |T'.basis.i₂₂| ≤ H / N at hd
  rw [lastMode_shellPeriodBasis_linear]
  let v := rgTorusPeriodLinearMap T'.basis u
  have hcoord := rgTorusCutCoordinates_periodMap T'.basis u
  have hfirst : |u.1| ≤ 2 * (H / N) * momentumNorm v := by
    rw [← congrArg Prod.fst hcoord]
    change |T'.basis.i₁₁ * v.1 + T'.basis.i₁₂ * v.2| ≤ _
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have hv := momentumProductNorm_le v
    have h1 := mul_le_mul ha ((le_max_left _ _).trans hv) (abs_nonneg _) (by positivity : 0 ≤ H / N)
    have h2 := mul_le_mul hb ((le_max_right _ _).trans hv) (abs_nonneg _) (by positivity : 0 ≤ H / N)
    exact (add_le_add h1 h2).trans_eq (by ring)
  have hsecond : |u.2| ≤ 2 * (H / N) * momentumNorm v := by
    rw [← congrArg Prod.snd hcoord]
    change |T'.basis.i₂₁ * v.1 + T'.basis.i₂₂ * v.2| ≤ _
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have hv := momentumProductNorm_le v
    have h1 := mul_le_mul hc ((le_max_left _ _).trans hv) (abs_nonneg _) (by positivity : 0 ≤ H / N)
    have h2 := mul_le_mul hd ((le_max_right _ _).trans hv) (abs_nonneg _) (by positivity : 0 ≤ H / N)
    exact (add_le_add h1 h2).trans_eq (by ring)
  have hu : momentumNorm u ≤ 4 * (H / N) * momentumNorm v := by
    refine (momentumNorm_le_sqrt_two_mul_productNorm u).trans ?_
    have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hm : ‖u‖ ≤ 2 * (H / N) * momentumNorm v := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_le hfirst hsecond
    exact (mul_le_mul h2 hm (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  change (4 * H)⁻¹ * N * momentumNorm u ≤ momentumNorm v
  rw [show (4 * H)⁻¹ * N * momentumNorm u = momentumNorm u / (4 * (H / N)) by
    field_simp [hH.ne', hN.ne']]
  exact (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hu)

/-- The other direction of the real period-map estimate controls the
reciprocal grid count for the actual reflected period basis (Definition 4.3 [`def:rg-admissible`]; Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_shellPeriodBasis_upper (T : RGTorusShape) {H : ℝ} (hH : 0 ≤ H)
    (hshape : rgTorusShapeNorm T ≤ H) (u : ℝ × ℝ) :
    momentumNorm ((lastMode_shellPeriodBasis T).linear u) ≤
      (4 * H) * (T.scale : ℝ) * momentumNorm u := by
  let T' := rgKasteleynModeTorus T
  let N : ℝ := T.scale
  have hshape' : rgTorusShapeNorm T' ≤ H := by
    simpa only [T', rgKasteleynModeTorus_shapeNorm] using hshape
  obtain ⟨ha, hb, hc, hd⟩ := rgPeriodBasis_entry_bounds T' hshape'
  have hbound (a b : ℝ) (ha : |a| ≤ H * N) (hb : |b| ≤ H * N) :
      |u.1 * a + u.2 * b| ≤ 2 * (H * N) * momentumNorm u := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have hv := momentumProductNorm_le u
    have h1 := mul_le_mul ((le_max_left ‖u.1‖ ‖u.2‖).trans hv) ha
      (abs_nonneg _) (momentumNorm_nonneg _)
    have h2 := mul_le_mul ((le_max_right ‖u.1‖ ‖u.2‖).trans hv) hb
      (abs_nonneg _) (momentumNorm_nonneg _)
    rw [Real.norm_eq_abs] at h1 h2
    exact (add_le_add h1 h2).trans_eq (by ring)
  rw [lastMode_shellPeriodBasis_linear]
  let v := rgTorusPeriodLinearMap T'.basis u
  have hv : ‖v‖ ≤ 2 * (H * N) * momentumNorm u := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (hbound _ _ ha hb) (hbound _ _ hc hd)
  change momentumNorm v ≤ (4 * H) * N * momentumNorm u
  have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  exact (momentumNorm_le_sqrt_two_mul_productNorm v).trans
    ((mul_le_mul h2 hv (norm_nonneg _) (by norm_num)).trans_eq (by ring))

/-- The physical grid has two flavours and one row for each character.
Its cardinality dominates the scale for sufficiently large tori in a
bounded-shape family (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_shellGrid_card_ge_scale (T : RGTorusShape) {H : ℝ} (hH : 0 < H)
    (hshape : rgTorusShapeNorm T ≤ H) (hsize : H ^ 2 / 4 ≤ (T.scale : ℝ))
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T)) :
    (T.scale : ℝ) ≤ d := by
  have hd := Fintype.card_congr grid
  simp only [FiniteVolumeBBFGrid, Fintype.card_fin, Fintype.card_prod, AddChar.card_eq,
    witnessLastMode_card_modeQuotient T] at hd
  have hV : 0 < (rgTorusVolume T : ℝ) := by exact_mod_cast rgPeriodBasisVolume_pos T.basis
  have h := (div_le_iff₀ hV).mp (witnessLastMode_inverseVolume_le T H hshape)
  have hn : 0 < (T.scale : ℝ) := by positivity
  rw [hd, Nat.cast_mul, Nat.cast_ofNat]
  apply (le_of_mul_le_mul_left ?_ (show 0 < H ^ 2 from sq_pos_of_pos hH))
  calc
    H ^ 2 * (T.scale : ℝ) ≤ 4 * (T.scale : ℝ) ^ 2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hsize hn.le]
    _ ≤ H ^ 2 * (2 * (rgTorusVolume T : ℝ)) := by linarith only [h]

end TiltedIsing.Impl.Transfer
