-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HmsosRgCarrierMaps

/-! # Physical diagonal periods as a generic RG torus

The columns are ΥΓ from §3.1.3 [`sec:periodic-hmsos`], in the t-coordinates.
The real inverse is retained as required by the bounded-shape RG carrier.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge
noncomputable section

/-- The standard basis of the physical diagonal torus. -/
def hmsosRgPeriodBasis (n Θ₁ Θ₂ : ℕ+) : RGPeriodBasis where
  a := (n : ℕ)+(Θ₁ : ℕ)
  b := (Θ₂ : ℕ)
  c := (Θ₁ : ℕ)
  d := (n : ℕ)+(Θ₂ : ℕ)
  i₁₁ := ((n : ℕ)+(Θ₂ : ℕ) : ℝ) / ((n : ℕ)*((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ)) : ℝ)
  i₁₂ := -((Θ₂ : ℕ) : ℝ) / ((n : ℕ)*((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ)) : ℝ)
  i₂₁ := -((Θ₁ : ℕ) : ℝ) / ((n : ℕ)*((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ)) : ℝ)
  i₂₂ := ((n : ℕ)+(Θ₁ : ℕ) : ℝ) / ((n : ℕ)*((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ)) : ℝ)
  left₁₁ := by
    have hn : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
    push_cast
    field_simp
    <;> ring
  left₁₂ := by push_cast; ring
  left₂₁ := by push_cast; ring
  left₂₂ := by
    have hn : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
    push_cast
    field_simp
    <;> ring
  right₁₁ := by
    have hn : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
    push_cast
    field_simp
    <;> ring
  right₁₂ := by push_cast; ring
  right₂₁ := by push_cast; ring
  right₂₂ := by
    have hn : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
    push_cast
    field_simp
    <;> ring

/-- The columns generate exactly the existing physical diagonal lattice. -/
theorem hmsosRgPeriodBasis_lattice (n Θ₁ Θ₂ : ℕ+) :
    rgPeriodLattice (hmsosRgPeriodBasis n Θ₁ Θ₂) = diagonalLattice n Θ₁ Θ₂ := by
  apply le_antisymm
  · apply (AddSubgroup.closure_le _).mpr
    rintro x ⟨i,rfl⟩
    fin_cases i
    · exact ⟨(1,0),by simp [diagonalPeriods_apply,hmsosRgPeriodBasis]⟩
    · exact ⟨(0,1),by simp [diagonalPeriods_apply,hmsosRgPeriodBasis]⟩
  · rintro x ⟨⟨u,v⟩,rfl⟩
    have ha : ((hmsosRgPeriodBasis n Θ₁ Θ₂).a,(hmsosRgPeriodBasis n Θ₁ Θ₂).c) ∈
        rgPeriodLattice (hmsosRgPeriodBasis n Θ₁ Θ₂) :=
      AddSubgroup.subset_closure ⟨0,rfl⟩
    have hb : ((hmsosRgPeriodBasis n Θ₁ Θ₂).b,(hmsosRgPeriodBasis n Θ₁ Θ₂).d) ∈
        rgPeriodLattice (hmsosRgPeriodBasis n Θ₁ Θ₂) :=
      AddSubgroup.subset_closure ⟨1,rfl⟩
    have hh := add_mem (zsmul_mem ha u) (zsmul_mem hb v)
    convert hh using 1 <;> ext <;>
      simp [diagonalPeriods_apply,hmsosRgPeriodBasis,smul_eq_mul] <;> ring

/-- A physical diagonal torus in the generic RG carrier, with its actual periods. -/
def hmsosRgTorusShape (n Θ₁ Θ₂ : ℕ+) : RGTorusShape where
  scale := n
  basis := hmsosRgPeriodBasis n Θ₁ Θ₂
  quotient_finite := by
    rw [hmsosRgPeriodBasis_lattice]
    infer_instance

end
end TiltedIsing.Impl.RG
