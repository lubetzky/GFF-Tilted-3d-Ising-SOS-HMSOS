-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCoefficientRgParameter
import Mathlib.Algebra.Order.Ring.Abs

/-! # Winding labels of the selected coefficient-RG torus

Theorem 5.1 [`thm:coefficient-rg`]. The scale and subgroup determine both winding labels
in a physical torus, so the choice in the K2 carrier preserves the periods.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.RG TiltedIsing.Impl.Lozenge

/-- The two windings are determined by the diagonal period lattice at fixed scale. -/
theorem hmsosRgWindings_eq_of_lattice_eq (n a b c d : ℕ+)
    (hL : diagonalLattice n a b = diagonalLattice n c d) :
    a = c ∧ b = d := by
  have hcard := congrArg (fun L : AddSubgroup HexCoord => Nat.card (HexCoord ⧸ L)) hL
  change Nat.card (DiagonalTorus n a b) = Nat.card (DiagonalTorus n c d) at hcard
  rw [diagonalTorus_card, diagonalTorus_card, torusArea, torusArea] at hcard
  have hsum := Nat.eq_of_mul_eq_mul_left n.pos hcard
  have hs : (n : ℤ) + (a : ℕ) + (b : ℕ) = (n : ℤ) + (c : ℕ) + (d : ℕ) := by
    exact_mod_cast hsum
  have hdvd (k : ℤ) (hk : (k,k) ∈ diagonalLattice n a b) :
      (n : ℤ) + (a : ℕ) + (b : ℕ) ∣ k := by
    obtain ⟨⟨u,v⟩, hu⟩ := hk
    have h₁ := congrArg Prod.fst hu
    have h₂ := congrArg Prod.snd hu
    rw [diagonalPeriods_apply] at h₁ h₂
    change u * (n : ℤ) + u * (a : ℤ) + v * (b : ℤ) = k at h₁
    change v * (n : ℤ) + u * (a : ℤ) + v * (b : ℤ) = k at h₂
    have hn : (0 : ℤ) < n := by exact_mod_cast n.pos
    have hmul : (n : ℤ) * (u - v) = 0 := by linarith
    have huv : u = v := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hn.ne')
    refine ⟨u, ?_⟩
    rw [← h₁, ← huv]
    ring
  have ha₁ : diagonalPeriods n a b (1,0) ∈ diagonalLattice n a b := ⟨(1,0), rfl⟩
  have hc₁ : diagonalPeriods n c d (1,0) ∈ diagonalLattice n a b := by
    rw [hL]
    exact ⟨(1,0), rfl⟩
  have hz : ((c : ℤ) - (a : ℤ), (c : ℤ) - (a : ℤ)) ∈ diagonalLattice n a b := by
    convert sub_mem hc₁ ha₁ using 1 <;> ext <;> simp [diagonalPeriods_apply, Prod.sub_def] <;> omega
  have hd := hdvd _ hz
  have ha : (a : ℤ) = (c : ℤ) := by
    by_contra hne
    have hne' : ((c : ℕ) - (a : ℕ) : ℤ) ≠ 0 := by omega
    have hh := Int.le_of_dvd (show 0 < |((c : ℕ) - (a : ℕ) : ℤ)| from abs_pos.mpr hne')
      ((dvd_abs _ _).mpr hd)
    have hn : (0 : ℤ) < n := by exact_mod_cast n.pos
    have hb : (0 : ℤ) < b := by exact_mod_cast b.pos
    have hd' : (0 : ℤ) < d := by exact_mod_cast d.pos
    rw [le_abs] at hh
    omega
  exact ⟨by exact_mod_cast ha, by exact_mod_cast (show (b : ℤ) = (d : ℤ) by omega)⟩

/-- The physical triple recovered from a matching period subgroup is the triple
used to select the torus. -/
theorem hmsosRgShapePeriods_eq_of_scale_lattice
    (K : Set (ℝ × ℝ)) (T : RGTorusShape) (hT : T ∈ hmsosRgTori K)
    (n Θ₁ Θ₂ : ℕ+) (hn : T.scale = n)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂) :
    hmsosRgShapePeriods T hT = (n, Θ₁, Θ₂) := by
  generalize hp : hmsosRgShapePeriods T hT = p
  obtain ⟨m, a, b⟩ := p
  have hs := hmsosRgShapePeriods_scale T hT
  have hL' := hmsosRgShapePeriods_lattice T hT
  rw [hp] at hs hL'
  change T.scale = m at hs
  subst m
  rw [hn] at hL'
  obtain ⟨h₁, h₂⟩ := hmsosRgWindings_eq_of_lattice_eq n a b Θ₁ Θ₂ (hL'.symm.trans hL)
  subst a
  subst b
  rw [hn]

end TiltedIsing.Impl.Transfer
end
