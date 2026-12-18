-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicQuotientActivity
public import TiltedIsing.Impl.Transfer.PhysicalPalmReference

/-! # Physical heights of the retained quotient fiber
§6.2.3 [`sec:hmsos-rooting`]. This is the carrier bridge between the complete
physical fibers and the RG hard-core gas. Positive physical windings turn
the sorting-column ends into vertical ends; no slab cutoff is imposed. -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section

/-- Undo the sorting-coordinate relabeling in the RG quotient fiber,
§6.2.3 [`sec:hmsos-rooting`]. -/
def physicalHmsosQuotientSpin {n Θ₁ Θ₂ : ℕ+}
    {h : QuotientPeriodicHeight (periodicFootprintQuotient n Θ₁ Θ₂)}
    (q : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) h) : Cube → Bool :=
  fun c => q.1 (c.2.1,c.2.2,c.1)

/-- The retained quotient state has the original physical periods,
§6.2.3 [`sec:hmsos-rooting`]. -/
theorem physicalHmsosQuotientSpin_period {n Θ₁ Θ₂ : ℕ+}
    {h : QuotientPeriodicHeight (periodicFootprintQuotient n Θ₁ Θ₂)}
    (q : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) h)
    (a : HexCoord) (c : Cube) :
    physicalHmsosQuotientSpin q (c + physicalPeriods n Θ₁ Θ₂ a) =
      physicalHmsosQuotientSpin q c := by
  have hp := q.2.1 (transversePeriodEquiv n Θ₁ Θ₂ a) (c.2.1,c.2.2,c.1)
  rw [← footprintSortCube_period n Θ₁ Θ₂ a]
  exact hp

/-- The two retained transverse monotonicities are precisely physical
monotonicity in coordinates two and three (§6.2.3 [`sec:hmsos-rooting`]). -/
theorem physicalHmsosQuotientSpin_monotone {n Θ₁ Θ₂ : ℕ+}
    {h : QuotientPeriodicHeight (periodicFootprintQuotient n Θ₁ Θ₂)}
    (q : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) h)
    (hq : HMSOSLocalMonotonicity q.1) :
    AntitoneIn 1 (physicalHmsosQuotientSpin q) ∧
      AntitoneIn 2 (physicalHmsosQuotientSpin q) := by
  constructor
  · intro c
    exact hq.1 (c.2.1,c.2.2,c.1)
  · intro c
    exact hq.2 (c.2.1,c.2.2,c.1)

/-- Sorting-column ends and positive first winding imply physical vertical
ends for every retained state, §6.2.3 [`sec:hmsos-rooting`]. -/
theorem physicalHmsosQuotientSpin_ends {n Θ₁ Θ₂ : ℕ+}
    {h : QuotientPeriodicHeight (periodicFootprintQuotient n Θ₁ Θ₂)}
    (q : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) h)
    (hq : HMSOSLocalMonotonicity q.1) :
    HasFiberEnds 2 (physicalHmsosQuotientSpin q) := by
  intro c
  have hf : Antitone (fiber 2 (physicalHmsosQuotientSpin q) c) :=
    antitone_int_of_succ_le (by
      intro k
      exact (physicalHmsosQuotientSpin_monotone q hq).2 (c.1,c.2.1,k))
  obtain ⟨⟨L,hL⟩,R,hR⟩ := q.2.2.1.1 (c.2.1,0)
  have hn : (0 : ℤ) < (n : ℕ) := by exact_mod_cast n.pos
  have hΘ : (0 : ℤ) < (Θ₁ : ℕ) := by exact_mod_cast Θ₁.pos
  have hperiod (a : ℤ) :
      physicalHmsosQuotientSpin q (c.1,c.2.1,a*(Θ₁ : ℕ)) =
        q.1 (c.2.1,0,c.1+a*(n : ℕ)) := by
    have hp := physicalHmsosQuotientSpin_period q (a,0)
      (c.1,c.2.1,a*(Θ₁ : ℕ))
    simpa [physicalHmsosQuotientSpin,physicalPeriods,Prod.add_def] using hp.symm
  let a : ℤ := |L-c.1|+1
  let b : ℤ := |R-c.1|+1
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hal : c.1 + (-a)*(n : ℕ) < L := by
    have := le_abs_self (L-c.1)
    have := neg_le_abs (L-c.1)
    have hm : a ≤ a*(n : ℕ) := by nlinarith
    dsimp [a] at *
    nlinarith
  have hbr : R ≤ c.1+b*(n : ℕ) := by
    have := le_abs_self (R-c.1)
    have hm : b ≤ b*(n : ℕ) := by nlinarith
    dsimp [b] at *
    nlinarith
  have hlo : fiber 2 (physicalHmsosQuotientSpin q) c (-a*(Θ₁ : ℕ)) = true := by
    change physicalHmsosQuotientSpin q (c.1,c.2.1,-a*(Θ₁ : ℕ)) = true
    rw [hperiod]
    exact hL _ hal
  have hhi : fiber 2 (physicalHmsosQuotientSpin q) c (b*(Θ₁ : ℕ)) = false := by
    change physicalHmsosQuotientSpin q (c.1,c.2.1,b*(Θ₁ : ℕ)) = false
    rw [hperiod]
    exact hR _ hbr
  constructor
  · refine ⟨-a*(Θ₁ : ℕ),fun k hk => ?_⟩
    have hh := hf hk.le
    rw [hlo] at hh
    cases hh' : fiber 2 (physicalHmsosQuotientSpin q) c k <;> simp_all [Bool.le_iff_imp]
  · refine ⟨b*(Θ₁ : ℕ),fun k hk => ?_⟩
    have hh := hf hk
    rw [hhi] at hh
    cases hh' : fiber 2 (physicalHmsosQuotientSpin q) c k <;> simp_all [Bool.le_iff_imp]

/-- Every retained quotient state is an actual physical height graph,
§6.2.3 [`sec:hmsos-rooting`]. -/
theorem physicalHmsosQuotientSpin_graph {n Θ₁ Θ₂ : ℕ+}
    {h : QuotientPeriodicHeight (periodicFootprintQuotient n Θ₁ Θ₂)}
    (q : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) h)
    (hq : HMSOSLocalMonotonicity q.1) :
    IsGraphConfiguration (physicalHmsosQuotientSpin q) :=
  TiltedIsing.Impl.Interface.graphConfiguration_of_verticalAntitone _
    (physicalHmsosQuotientSpin_ends q hq) (physicalHmsosQuotientSpin_monotone q hq).2

/-- The graph of a retained quotient state satisfies the original physical
periods and HMSOS monotonicity (§6.2.3 [`sec:hmsos-rooting`]). -/
theorem physicalHmsosQuotientHeight_mem {n Θ₁ Θ₂ : ℕ+}
    {h : QuotientPeriodicHeight (periodicFootprintQuotient n Θ₁ Θ₂)}
    (q : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) h)
    (hq : HMSOSLocalMonotonicity q.1) :
    (fun x => TiltedIsing.columnHeight (physicalHmsosQuotientSpin q) x) ∈
      physicalHmsosRootingClass n Θ₁ Θ₂ := by
  let τ := physicalHmsosQuotientSpin q
  let H := fun x => TiltedIsing.columnHeight τ x
  have hg : ∀ (x : Square) (z : ℤ), τ (x.1,x.2,z) = decide (z < H x) :=
    physicalHmsosQuotientSpin_graph q hq
  have hshift (a : HexCoord) (x : Square) :
      H (x.1+(physicalPeriods n Θ₁ Θ₂ a).1,
        x.2+(physicalPeriods n Θ₁ Θ₂ a).2.1) =
      H x + (physicalPeriods n Θ₁ Θ₂ a).2.2 := by
    let γ := physicalPeriods n Θ₁ Θ₂ a
    have he (z : ℤ) : z+γ.2.2 < H (x.1+γ.1,x.2+γ.2.1) ↔ z < H x := by
      have hp := physicalHmsosQuotientSpin_period q a (x.1,x.2,z)
      change τ (x.1+γ.1,x.2+γ.2.1,z+γ.2.2) = τ (x.1,x.2,z) at hp
      rw [hg (x.1+γ.1,x.2+γ.2.1) (z+γ.2.2),hg x z] at hp
      exact decide_eq_decide.mp hp
    have hlo := he (H x)
    have hhi := he (H (x.1+γ.1,x.2+γ.2.1) - γ.2.2)
    dsimp [γ] at *
    omega
  constructor
  · intro x
    have h₁ := hshift (1,0) x
    have h₂ := hshift (0,1) x
    constructor
    · simpa [physicalPeriods,sub_eq_add_neg] using h₁
    · simpa [physicalPeriods,sub_eq_add_neg] using h₂
  · intro x
    have hm := (physicalHmsosQuotientSpin_monotone q hq).1
      (x.1,x.2,TiltedIsing.columnHeight τ x)
    change τ (x.1,x.2+1,H x) ≤ τ (x.1,x.2,H x) at hm
    rw [hg (x.1,x.2+1) (H x),hg x (H x)] at hm
    simp only [Bool.le_iff_imp] at hm
    change H (x.1,x.2+1) ≤ H x
    by_contra hn
    have ht : H x < H (x.1,x.2+1) := by omega
    have hf := hm (by simpa using ht)
    simpa using hf

end
end TiltedIsing.Impl.Transfer
