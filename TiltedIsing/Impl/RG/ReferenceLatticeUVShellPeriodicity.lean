-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVShellPosition
public import TiltedIsing.Impl.RG.ReferenceLatticeShellPositionBounds
import Mathlib.Tactic

/-! # Periodic magnitudes of ultraviolet shell kernels -/

public section

namespace TiltedIsing.Impl.RG

/-- Although a shell kernel is antiperiodic, its norm is a function on the
period lattice quotient. -/
theorem referenceLatticeTorusShellImageKernel_norm_add_period
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (h : ℤ) (ω : Bool) (x : ℝ × ℝ) (m : ℤ × ℤ) :
    ‖referenceLatticeTorusShellImageKernel χ B h ω
      (x + referenceLatticeMatrixApply B ((m.1 : ℝ), (m.2 : ℝ)))‖ =
      ‖referenceLatticeTorusShellImageKernel χ B h ω x‖ := by
  rw [referenceLatticeTorusShellImageKernel_add_period, norm_mul,
    referenceLattice_imageSign_norm, one_mul]

/-- The norm of any finite shell band is likewise periodic; the same sign
multiplies every shell. -/
theorem referenceLatticeTorusShellImageKernel_sum_norm_add_period
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (s : Finset ℤ) (ω : Bool) (x : ℝ × ℝ) (m : ℤ × ℤ) :
    ‖∑ h ∈ s, referenceLatticeTorusShellImageKernel χ B h ω
      (x + referenceLatticeMatrixApply B ((m.1 : ℝ), (m.2 : ℝ)))‖ =
      ‖∑ h ∈ s, referenceLatticeTorusShellImageKernel χ B h ω x‖ := by
  simp_rw [referenceLatticeTorusShellImageKernel_add_period, ← Finset.mul_sum,
    norm_mul, referenceLattice_imageSign_norm, one_mul]

/-- The physical period map from integer coordinates to the plane. -/
@[expose] def referenceLatticePeriodHom (B : Matrix (Fin 2) (Fin 2) ℝ) :
    (ℤ × ℤ) →+ (ℝ × ℝ) where
  toFun m := referenceLatticeMatrixApply B ((m.1 : ℝ), (m.2 : ℝ))
  map_zero' := by ext <;> simp [referenceLatticeMatrixApply]
  map_add' m n := by ext <;> simp [referenceLatticeMatrixApply] <;> ring

/-- The subgroup of physical periods, for arbitrary period matrix. -/
@[expose] def referenceLatticePeriodSubgroup (B : Matrix (Fin 2) (Fin 2) ℝ) :
    AddSubgroup (ℝ × ℝ) := (referenceLatticePeriodHom B).range

/-- The period subgroup is the integer span of the two period vectors. -/
theorem referenceLatticePeriodSubgroup_eq_span (B : Matrix (Fin 2) (Fin 2) ℝ) :
    referenceLatticePeriodSubgroup B =
      (Submodule.span ℤ {referenceLatticePeriodHom B (1, 0),
        referenceLatticePeriodHom B (0, 1)}).toAddSubgroup := by
  ext x
  constructor
  · rintro ⟨⟨m, n⟩, rfl⟩
    apply Submodule.mem_span_pair.mpr
    refine ⟨m, n, ?_⟩
    rw [← map_zsmul, ← map_zsmul, ← map_add]
    congr 1
    ext <;> simp
  · intro hx
    obtain ⟨m, n, hmn⟩ := Submodule.mem_span_pair.mp hx
    refine ⟨(m, n), ?_⟩
    rw [← hmn, ← map_zsmul, ← map_zsmul, ← map_add]
    congr 1
    ext <;> simp

/-- The shell magnitude descends to the physical period quotient. -/
@[expose] noncomputable def referenceLatticeTorusShellMagnitude
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (h : ℤ) (ω : Bool) : (ℝ × ℝ) ⧸ referenceLatticePeriodSubgroup B → ℝ :=
  Quotient.lift (fun x => ‖referenceLatticeTorusShellImageKernel χ B h ω x‖) (by
    intro x y hxy
    have hp := QuotientAddGroup.leftRel_apply.mp hxy
    obtain ⟨m, hm⟩ := hp
    have hy : y = x + referenceLatticeMatrixApply B ((m.1 : ℝ), (m.2 : ℝ)) := by
      change referenceLatticePeriodHom B m = -x + y at hm
      dsimp [referenceLatticePeriodHom] at hm
      rw [hm]
      abel
    rw [hy, referenceLatticeTorusShellImageKernel_norm_add_period])

/-- The quotient shell magnitude evaluates to the norm at any representative. -/
theorem referenceLatticeTorusShellMagnitude_mk
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (h : ℤ) (ω : Bool) (x : ℝ × ℝ) :
    referenceLatticeTorusShellMagnitude χ B h ω (QuotientAddGroup.mk x) =
      ‖referenceLatticeTorusShellImageKernel χ B h ω x‖ := rfl

/-- The magnitude of a finite shell band descends to the period quotient. -/
@[expose] noncomputable def referenceLatticeTorusShellBandMagnitude
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (s : Finset ℤ) (ω : Bool) : (ℝ × ℝ) ⧸ referenceLatticePeriodSubgroup B → ℝ :=
  Quotient.lift (fun x => ‖∑ h ∈ s, referenceLatticeTorusShellImageKernel χ B h ω x‖) (by
    intro x y hxy
    have hp := QuotientAddGroup.leftRel_apply.mp hxy
    obtain ⟨m, hm⟩ := hp
    have hy : y = x + referenceLatticeMatrixApply B ((m.1 : ℝ), (m.2 : ℝ)) := by
      change referenceLatticePeriodHom B m = -x + y at hm
      dsimp [referenceLatticePeriodHom] at hm
      rw [hm]
      abel
    rw [hy, referenceLatticeTorusShellImageKernel_sum_norm_add_period])

/-- Evaluation of a band magnitude does not depend on the representative. -/
theorem referenceLatticeTorusShellBandMagnitude_mk
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (s : Finset ℤ) (ω : Bool) (x : ℝ × ℝ) :
    referenceLatticeTorusShellBandMagnitude χ B s ω (QuotientAddGroup.mk x) =
      ‖∑ h ∈ s, referenceLatticeTorusShellImageKernel χ B h ω x‖ := rfl

/-- The quotient shell magnitude inherits the large-mesh estimate with
constants independent of the shape in a compact admissible family. -/
theorem referenceLatticeTorusShellMagnitude_compact_large_mesh_bound
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ B ∈ K, ∀ t : ℝ, 0 < t → ∀ h : ℤ,
      1 ≤ (2 : ℝ) ^ h * (t * a) → ∀ (ω : Bool)
      (x : (ℝ × ℝ) ⧸ referenceLatticePeriodSubgroup (t • B)),
      referenceLatticeTorusShellMagnitude χ (t • B) h ω x ≤ C * (2 : ℝ) ^ h := by
  obtain ⟨a, C, ha, hC, hb⟩ :=
    referenceLattice_compact_dilated_shell_large_mesh_all_positions_bound χ K hK hdet
  refine ⟨a, C, ha, hC, ?_⟩
  intro B hB t ht h hm ω x
  refine Quotient.inductionOn x ?_
  intro y
  exact hb B hB t ht h hm ω y

/-- The corresponding quotient estimate in the small-mesh regime retains
its explicit mesh factor. -/
theorem referenceLatticeTorusShellMagnitude_compact_small_mesh_bound
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ B ∈ K, ∀ t : ℝ, 0 < t → ∀ h : ℤ,
      (2 : ℝ) ^ h * (t * a) ≤ 1 → ∀ (ω : Bool)
      (x : (ℝ × ℝ) ⧸ referenceLatticePeriodSubgroup (t • B)),
      referenceLatticeTorusShellMagnitude χ (t • B) h ω x ≤
        C * (2 : ℝ) ^ h / ((2 : ℝ) ^ h * (t * a)) ^ 2 := by
  obtain ⟨a, C, ha, hC, hb⟩ :=
    referenceLattice_compact_dilated_shell_all_positions_bound χ K hK hdet
  refine ⟨a, C, ha, hC, ?_⟩
  intro B hB t ht h hm ω x
  refine Quotient.inductionOn x ?_
  intro y
  exact hb B hB t ht h hm ω y

end TiltedIsing.Impl.RG
