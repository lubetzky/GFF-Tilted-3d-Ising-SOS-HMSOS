-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.ColumnCarrierPlanarBounds
public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicLocalization

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- Two points on the same physical vertical column, represented in an
embedded transverse box, have exactly the box representatives' vertical separation. -/
theorem sosColumnCarrier_pair_of_box {n Θ₁ Θ₂ : ℕ+}
    (W : Set Cube)
    (hinj : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ 2)
      (axisPlanePoint 2 '' W))
    (z : Square) (k l : ℤ)
    (hk : (QuotientAddGroup.mk (z.1,z.2,k) : Cube ⧸ physicalLattice n Θ₁ Θ₂) ∈
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) '' W)
    (hl : (QuotientAddGroup.mk (z.1,z.2,l) : Cube ⧸ physicalLattice n Θ₁ Θ₂) ∈
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) '' W) :
    ∃ u ∈ W, ∃ v ∈ W, k - l = u.2.2 - v.2.2 := by
  obtain ⟨u, hu, heu⟩ := hk
  obtain ⟨v, hv, hev⟩ := hl
  obtain ⟨a, ha⟩ := (QuotientAddGroup.eq_iff_sub_mem.mp heu : u - (z.1,z.2,k) ∈ physicalLattice n Θ₁ Θ₂)
  obtain ⟨b, hb⟩ := (QuotientAddGroup.eq_iff_sub_mem.mp hev : v - (z.1,z.2,l) ∈ physicalLattice n Θ₁ Θ₂)
  have he : (QuotientAddGroup.mk (axisPlanePoint 2 u) : AxisSquareTorus n Θ₁ Θ₂ 2) =
      QuotientAddGroup.mk (axisPlanePoint 2 v) := by
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    refine ⟨a - b, ?_⟩
    have ha' := congrArg (axisPlanePoint 2) ha
    have hb' := congrArg (axisPlanePoint 2) hb
    change axisPeriodMap n Θ₁ Θ₂ 2 (a - b) = axisPlanePoint 2 u - axisPlanePoint 2 v
    ext <;> simp [axisPeriodMap, axisProjection, axisPlanePoint, physicalPeriods, Prod.sub_def, Prod.mk.injEq] at * <;> nlinarith
  have huv := hinj (Set.mem_image_of_mem _ hu) (Set.mem_image_of_mem _ hv) he
  change (u.1, u.2.1) = (v.1, v.2.1) at huv
  have ha₁ := congrArg (fun c : Cube => c.1) ha
  have hb₁ := congrArg (fun c : Cube => c.1) hb
  have ha₂ := congrArg (fun c : Cube => c.2.1) ha
  have hb₂ := congrArg (fun c : Cube => c.2.1) hb
  have ha₃ := congrArg (fun c : Cube => c.2.2) ha
  have hb₃ := congrArg (fun c : Cube => c.2.2) hb
  simp only [physicalPeriods, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Prod.fst_sub, Prod.snd_sub] at ha₁ hb₁ ha₂ hb₂ ha₃ hb₃
  have hu₁ : u.1 = v.1 := congrArg (fun p : Square => p.1) huv
  have hu₂ : u.2.1 = v.2.1 := congrArg (fun p : Square => p.2) huv
  have hn : (0 : ℤ) < (n : ℕ) := by exact_mod_cast n.pos
  have hab₁ : a.1 = b.1 := by nlinarith
  have hab₂ : a.2 = b.2 := by nlinarith
  refine ⟨u, hu, v, hv, ?_⟩
  rw [hab₁, hab₂] at ha₃
  linarith

/-- A vertical graph displacement is bounded by a bound on the separation
of any two changed levels. -/
theorem columnHeight_sub_le_of_changed_pair (σ τ : Cube → Bool)
    (hσ : IsGraphConfiguration σ) (hτ : IsGraphConfiguration τ)
    (z : Square) (D : ℤ) (hD : 0 ≤ D)
    (hc : ∀ k l, σ (z.1,z.2,k) ≠ τ (z.1,z.2,k) →
      σ (z.1,z.2,l) ≠ τ (z.1,z.2,l) → |k-l| ≤ D) :
    |TiltedIsing.columnHeight σ z - TiltedIsing.columnHeight τ z| ≤ D + 1 := by
  let a := TiltedIsing.columnHeight σ z
  let b := TiltedIsing.columnHeight τ z
  have ha (k) := hσ z k
  have hb (k) := hτ z k
  change |a-b| ≤ _
  rcases lt_trichotomy a b with hab | hab | hab
  · have hh := hc a (b-1)
      (by rw [ha a, hb a]; simp [a,b] at hab ⊢; omega)
      (by rw [ha (b-1), hb (b-1)]; simp [a,b] at hab ⊢; omega)
    change |a - (b-1)| ≤ D at hh
    rw [abs_le] at hh ⊢
    constructor <;> omega
  · simp [hab]
    omega
  · have hh := hc b (a-1)
      (by rw [ha b, hb b]; simp [a,b] at hab ⊢; omega)
      (by rw [ha (a-1), hb (a-1)]; simp [a,b] at hab ⊢; omega)
    change |b - (a-1)| ≤ D at hh
    rw [abs_le] at hh ⊢
    constructor <;> omega

/-- Physical column bounds from actual periodic confinement, retaining
all period offsets. This helper's embedding inputs are supplied. -/
theorem sosColumnCarrier_periodic_of_localization {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (L U : Fin 3 → ℤ) (hLU : L 2 ≤ U 2)
    (hinj : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ 2)
      (axisPlanePoint 2 '' (planarHistory_boxWindow L U : Set Cube)))
    (hloc : ∀ c, (QuotientAddGroup.mk c : Cube ⧸ physicalLattice n Θ₁ Θ₂) ∉
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) ''
        (planarHistory_boxWindow L U : Set Cube) →
      h.intermediate c = φ.1 c ∧ h.finalSurface c = φ.1 c) :
    ∀ z : Square,
      |TiltedIsing.columnHeight h.intermediate z - TiltedIsing.columnHeight φ.1 z| +
      |TiltedIsing.columnHeight h.finalSurface z - TiltedIsing.columnHeight h.intermediate z| ≤
        2 * (U 2 - L 2 + 3) := by
  have hpair (z : Square) (k l : ℤ)
      (hk : h.intermediate (z.1,z.2,k) ≠ φ.1 (z.1,z.2,k) ∨
        h.finalSurface (z.1,z.2,k) ≠ h.intermediate (z.1,z.2,k))
      (hl : h.intermediate (z.1,z.2,l) ≠ φ.1 (z.1,z.2,l) ∨
        h.finalSurface (z.1,z.2,l) ≠ h.intermediate (z.1,z.2,l)) :
      |k-l| ≤ U 2 - L 2 + 2 := by
    have hm (j : ℤ) (hj : h.intermediate (z.1,z.2,j) ≠ φ.1 (z.1,z.2,j) ∨
        h.finalSurface (z.1,z.2,j) ≠ h.intermediate (z.1,z.2,j)) :
        (QuotientAddGroup.mk (z.1,z.2,j) : Cube ⧸ physicalLattice n Θ₁ Θ₂) ∈
          (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) ''
            (planarHistory_boxWindow L U : Set Cube) := by
      by_contra hn
      obtain ⟨hH,hS⟩ := hloc _ hn
      rcases hj with hj | hj
      · exact hj hH
      · exact hj (hS.trans hH.symm)
    obtain ⟨u, hu, v, hv, he⟩ := sosColumnCarrier_pair_of_box _ hinj z k l (hm k hk) (hm l hl)
    have hu' := (planarHistory_mem_cubeBox _ _ u).mp hu 2
    have hv' := (planarHistory_mem_cubeBox _ _ v).mp hv 2
    change L 2 - 1 ≤ u.2.2 ∧ u.2.2 ≤ U 2 + 1 at hu'
    change L 2 - 1 ≤ v.2.2 ∧ v.2.2 ≤ U 2 + 1 at hv'
    rw [he, abs_le]
    constructor <;> omega
  intro z
  have hgφ := sosColumnCarrier_verticalGraph φ.1
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ _ _ (Classical.choose_spec φ.2) 2) hφ.2.2
  have hgH := h.intermediateHmsos.1
  have hgS := sosColumnCarrier_verticalGraph h.finalSurface
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ _ _ (Classical.choose_spec h.finalPeriodic) 2) h.finalSos
  have h₁ := columnHeight_sub_le_of_changed_pair _ _ hgH hgφ z (U 2 - L 2 + 2)
    (by omega) (fun k l hk hl => hpair z k l (Or.inl hk) (Or.inl hl))
  have h₂ := columnHeight_sub_le_of_changed_pair _ _ hgS hgH z (U 2 - L 2 + 2)
    (by omega) (fun k l hk hl => hpair z k l (Or.inr hk) (Or.inr hl))
  omega

end
end TiltedIsing.Impl.Sos
end

/-!
## Statements

Statements are verbatim in the namespace and section context above.

### `sosColumnCarrier_pair_of_box`

```lean
theorem sosColumnCarrier_pair_of_box {n Θ₁ Θ₂ : ℕ+}
    (W : Set Cube)
    (hinj : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ 2)
      (axisPlanePoint 2 '' W))
    (z : Square) (k l : ℤ)
    (hk : (QuotientAddGroup.mk (z.1,z.2,k) : Cube ⧸ physicalLattice n Θ₁ Θ₂) ∈
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) '' W)
    (hl : (QuotientAddGroup.mk (z.1,z.2,l) : Cube ⧸ physicalLattice n Θ₁ Θ₂) ∈
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) '' W) :
    ∃ u ∈ W, ∃ v ∈ W, k - l = u.2.2 - v.2.2
```

* Typed binders retain the actual history, reference, event, box and pattern carriers.
* The explicit quantifiers retain their displayed order and constant scope.
* The final equality, bound or definition is the helper interface used by the source nodes; additional proof inputs remain confined to this helper.

### `columnHeight_sub_le_of_changed_pair`

```lean
theorem columnHeight_sub_le_of_changed_pair (σ τ : Cube → Bool)
    (hσ : IsGraphConfiguration σ) (hτ : IsGraphConfiguration τ)
    (z : Square) (D : ℤ) (hD : 0 ≤ D)
    (hc : ∀ k l, σ (z.1,z.2,k) ≠ τ (z.1,z.2,k) →
      σ (z.1,z.2,l) ≠ τ (z.1,z.2,l) → |k-l| ≤ D) :
    |TiltedIsing.columnHeight σ z - TiltedIsing.columnHeight τ z| ≤ D + 1
```

* Typed binders retain the actual history, reference, event, box and pattern carriers.
* The explicit quantifiers retain their displayed order and constant scope.
* The final equality, bound or definition is the helper interface used by the source nodes; additional proof inputs remain confined to this helper.

### `sosColumnCarrier_periodic_of_localization`

```lean
theorem sosColumnCarrier_periodic_of_localization {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (L U : Fin 3 → ℤ) (hLU : L 2 ≤ U 2)
    (hinj : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ 2)
      (axisPlanePoint 2 '' (planarHistory_boxWindow L U : Set Cube)))
    (hloc : ∀ c, (QuotientAddGroup.mk c : Cube ⧸ physicalLattice n Θ₁ Θ₂) ∉
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) ''
        (planarHistory_boxWindow L U : Set Cube) →
      h.intermediate c = φ.1 c ∧ h.finalSurface c = φ.1 c) :
    ∀ z : Square,
      |TiltedIsing.columnHeight h.intermediate z - TiltedIsing.columnHeight φ.1 z| +
      |TiltedIsing.columnHeight h.finalSurface z - TiltedIsing.columnHeight h.intermediate z| ≤
        2 * (U 2 - L 2 + 3)
```

* Typed binders retain the actual history, reference, event, box and pattern carriers.
* The explicit quantifiers retain their displayed order and constant scope.
* The final equality, bound or definition is the helper interface used by the source nodes; additional proof inputs remain confined to this helper.
-/
