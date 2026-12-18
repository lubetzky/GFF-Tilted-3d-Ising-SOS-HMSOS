-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityHistoryLift

/-! # The finite tilted carrier of a copied planar modification

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. Copying a finite physical modification creates no new
boundary condition: its slab cutoff follows from the finite changed patch.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- Signed height above the tilted reference plane, evaluated at cube centers. -/
def sosLocalitySlabLevel (n Θ₁ Θ₂ : ℕ+) (c : Cube) : ℝ :=
  (c.2.2 : ℝ) + 1 / 2 +
    (((Θ₁ : ℕ) : ℝ) * ((c.1 : ℝ) + 1 / 2) +
      ((Θ₂ : ℕ) : ℝ) * ((c.2.1 : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ)

/-- Slab height is constant on physical period orbits. -/
theorem sosLocalitySlabLevel_eq_of_quotient_eq (n Θ₁ Θ₂ : ℕ+) {c d : Cube}
    (h : (QuotientAddGroup.mk c : Cube ⧸ physicalLattice n Θ₁ Θ₂) =
      QuotientAddGroup.mk d) :
    sosLocalitySlabLevel n Θ₁ Θ₂ c = sosLocalitySlabLevel n Θ₁ Θ₂ d := by
  obtain ⟨p, hp⟩ := QuotientAddGroup.eq_iff_sub_mem.mp h
  have hc : c = d + physicalPeriods n Θ₁ Θ₂ p := by rw [hp]; abel
  rw [hc]
  have hn : ((n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
  simp only [sosLocalitySlabLevel, physicalPeriods, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, Prod.fst_add, Prod.snd_add, Int.cast_add, Int.cast_sub,
    Int.cast_neg, Int.cast_mul, Int.cast_natCast]
  field_simp
  ring

/-- Any quotient field differing from a periodic surface only on finitely
many physical orbits belongs to some finite tilted slab. -/
theorem sosSmallLocality_quotientState_periodic
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (S : Set Cube) (hS : S.Finite)
    (σ : LocalCopy.QuotientState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) S) :
    ∃ M : ℕ, (fun c => σ.1 (QuotientAddGroup.mk c)) ∈
      TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
  obtain ⟨M₀, hM₀⟩ := φ.2
  obtain ⟨b, hb⟩ := (hS.image (fun c => |sosLocalitySlabLevel n Θ₁ Θ₂ c|)).bddAbove
  obtain ⟨k, hk⟩ := exists_nat_gt b
  let M := max M₀ k
  have hM₀le : (M₀ : ℝ) ≤ M := by exact_mod_cast le_max_left M₀ k
  have hkM : (k : ℝ) ≤ M := by exact_mod_cast le_max_right M₀ k
  have hout (c : Cube) (hc : (M : ℝ) < |sosLocalitySlabLevel n Θ₁ Θ₂ c|) :
      (QuotientAddGroup.mk c : Cube ⧸ physicalLattice n Θ₁ Θ₂) ∉
        (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) '' S := by
    rintro ⟨d, hd, he⟩
    have hdlev := sosLocalitySlabLevel_eq_of_quotient_eq n Θ₁ Θ₂ he
    have hdb := hb ⟨d, hd, rfl⟩
    dsimp only at hdb
    rw [hdlev] at hdb
    linarith
  refine ⟨M, ?_, ?_, ?_⟩
  · intro c
    have hperiod (p : Square) : σ.1 (QuotientAddGroup.mk (c + physicalPeriods n Θ₁ Θ₂ p)) =
        σ.1 (QuotientAddGroup.mk c) := sosPhysicalPullback_periodic n Θ₁ Θ₂ σ.1 p c
    constructor
    · convert hperiod (1, 0) using 1 <;> congr 2 <;> simp [physicalPeriods, sub_eq_add_neg, Prod.add_def]
    · convert hperiod (0, 1) using 1 <;> congr 2 <;> simp [physicalPeriods, sub_eq_add_neg, Prod.add_def]
  · intro c hc
    have hlev : sosLocalitySlabLevel n Θ₁ Θ₂ c < -(M : ℝ) := by
      change (c.2.2 : ℝ) + 1 / 2 < _ at hc
      dsimp [sosLocalitySlabLevel]
      linarith
    have habs : (M : ℝ) < |sosLocalitySlabLevel n Θ₁ Θ₂ c| := by
      linarith [neg_le_abs (sosLocalitySlabLevel n Θ₁ Θ₂ c)]
    change σ.1 (QuotientAddGroup.mk c) = true
    apply (σ.2 _ (hout c habs)).trans
    change φ.1 c = true
    apply hM₀.2.1
    unfold TiltedIsing.InBottomSlab at hc ⊢
    linarith
  · intro c hc
    have hlev : (M : ℝ) < sosLocalitySlabLevel n Θ₁ Θ₂ c := by
      change _ < (c.2.2 : ℝ) + 1 / 2 at hc
      dsimp [sosLocalitySlabLevel]
      linarith
    have habs : (M : ℝ) < |sosLocalitySlabLevel n Θ₁ Θ₂ c| :=
      hlev.trans_le (le_abs_self _)
    change σ.1 (QuotientAddGroup.mk c) = false
    apply (σ.2 _ (hout c habs)).trans
    change φ.1 c = false
    apply hM₀.2.2
    unfold TiltedIsing.InTopSlab at hc ⊢
    linarith

end
end TiltedIsing.Impl.Sos
end
