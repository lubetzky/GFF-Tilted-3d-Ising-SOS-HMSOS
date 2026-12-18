-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Hmsos.ConditionalLocalityBadCase
public import TiltedIsing.Impl.Hmsos.ConditionalLocalityPlanarKernelIdentification
public import TiltedIsing.Impl.Sos.HistoryScales
public import TiltedIsing.Impl.Lozenge.GeometryEntropy

/-! # Bad-case witness with derived scale hypotheses

The pointwise geometric helper keeps its source construction parameters explicit. This module
packages it in the standing large-temperature and compact-slope regime, deriving the periodic
witness, systole, and area hypotheses internally (the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Hmsos

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open Filter
open scoped Classical

/-- Fixed source periodic-witness parameters, obtained from `prop:periodic-witness` once and
then used throughout the conditional-locality scale regime. -/
noncomputable def hmsosConditionalLocalityWitnessData :
    {p : ℝ × ℝ // 0 < p.1 ∧ 0 < p.2 ∧ PeriodicFootprintWitnesses p.1 p.2} := by
  let hdata := TiltedIsing.Impl.Lozenge.periodicWitness 75 (by norm_num)
  let hCdata := Classical.choose hdata
  let hcdata := Classical.choose_spec hdata
  let C := Classical.choose hcdata
  let hprops := Classical.choose_spec hcdata
  exact ⟨(hCdata, C), hprops.1, hprops.2.1, hprops.2.2.2.2.1⟩

/-- The source witness event with derived scale and systole proofs hidden in the set membership.
Proof irrelevance makes it the same event for any valid derivation of those inequalities. -/
def hmsosConditionalLocalityBadWitnessEvent
    {n Θ₁ Θ₂ : ℕ+} (C c L R B : ℝ)
    (hwitness : PeriodicFootprintWitnesses C c)
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ) :
    Set (Finset (RGTorusEdgeOrbit (hmsosRgTorusShape n Θ₁ Θ₂))) :=
  {M | ∃ (hR : 2 ≤ R) (hL : C * R ^ 2 ≤ L) (hB : C * L ≤ B)
      (hsys : R ≤ c * flatTorusSystole n Θ₁ Θ₂),
      M ∈ hmsosBadWitnessEvent C c L R B hR hL hB hsys hwitness φ x s}

/-- A source defect type carries connectedness in its carrier, so the bad-case node does not add
connectedness of every present support as a separate premise (the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]). -/
abbrev HmsosConditionalLocalityConnectedDefect (n Θ₁ Θ₂ : ℕ+) :=
  {d : HmsosTwoCopyDefect n Θ₁ Θ₂ // PeriodicSupportConnected d.2}

/-- Forget the connectedness proof when forming the source support-overlap graph. -/
noncomputable def hmsosConditionalLocalityConnectedPresent {n Θ₁ Θ₂ : ℕ+}
    (present : Finset (HmsosConditionalLocalityConnectedDefect n Θ₁ Θ₂)) :
    Finset (HmsosTwoCopyDefect n Θ₁ Θ₂) := present.image Subtype.val

/-- The root in the source support carrier. -/
noncomputable def hmsosConditionalLocalityConnectedRoot {n Θ₁ Θ₂ : ℕ+}
    (present : Finset (HmsosConditionalLocalityConnectedDefect n Θ₁ Θ₂))
    (root : {d : HmsosConditionalLocalityConnectedDefect n Θ₁ Θ₂ // d ∈ present}) :
    {d : HmsosTwoCopyDefect n Θ₁ Θ₂ //
      d ∈ hmsosConditionalLocalityConnectedPresent present} := by
  refine ⟨root.1.1, ?_⟩
  exact Finset.mem_image.mpr ⟨root.1, root.2, rfl⟩

/-- Every support in the projected source carrier is connected, as required by the geometric
helper. -/
theorem hmsosConditionalLocalityConnectedPresent_supportConnected
    {n Θ₁ Θ₂ : ℕ+}
    (present : Finset (HmsosConditionalLocalityConnectedDefect n Θ₁ Θ₂)) :
    ∀ d ∈ hmsosConditionalLocalityConnectedPresent present, PeriodicSupportConnected d.2 := by
  intro d hd
  obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hd
  exact d'.property

/-- The positive witness-size coefficient allowed by the source's unspecified constant. -/
noncomputable def hmsosConditionalLocalityBadCaseWitnessScale : ℝ :=
  min (hmsosConditionalLocalityWitnessData.val.2 / 24)
    (hmsosConditionalLocalityWitnessData.val.1 ^ 2 / 96)

/-!
## `prop:hmsos-conditional-locality#bad-case`

Lean statement, verbatim:

```lean
theorem hmsosConditionalLocality_badCase
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ β₀ : ℝ, ∃ w : ℝ, 0 < w ∧ ∀ β : ℝ, β₀ ≤ β →
      ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ (n : ℕ) →
        (((Θ₁ : ℕ) : ℝ) / (n : ℕ), ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) ∈ K →
        ∀ r : ℕ,
        ∀ (φ : PeriodicFootprintReference n Θ₁ Θ₂)
          (present : Finset (HmsosConditionalLocalityConnectedDefect n Θ₁ Θ₂))
          (root : {d : HmsosConditionalLocalityConnectedDefect n Θ₁ Θ₂ // d ∈ present})
          (A : HmsosReferenceWindow n Θ₁ Θ₂)
          (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)),
          (hA : (A : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) ⊆
            hmsosReferenceBall o (r / 2)) →
          hmsosBoundaryComponentMeetsWindow φ
            (hmsosBoundaryComponent (hmsosConditionalLocalityConnectedPresent present)
              (hmsosConditionalLocalityConnectedRoot present root)) A →
          hmsosBoundaryComponentLeavesBall φ
            (hmsosBoundaryComponent (hmsosConditionalLocalityConnectedPresent present)
              (hmsosConditionalLocalityConnectedRoot present root)) o r →
          periodicFootprintBad φ (historyBudget β)
            (hmsosBoundaryComponentUnionSupport
              (hmsosBoundaryComponent (hmsosConditionalLocalityConnectedPresent present)
                (hmsosConditionalLocalityConnectedRoot present root))) →
          ∃ x ∈ (A : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))),
            hmsosReferenceMatchingRGEdges φ ∈
              hmsosConditionalLocalityBadWitnessEvent
                hmsosConditionalLocalityWitnessData.val.1
                hmsosConditionalLocalityWitnessData.val.2
                (historyLength β) (historyRadius β) (historyBudget β)
                hmsosConditionalLocalityWitnessData.property.2.2 φ x
                (Nat.floor (w * historyRadius β * r))
```

* Compact positive slope regime comes first as `K`, `hK`; the systole constant and `n₀` are
  selected from it before the periods and all radii, with `n₀` depending on `β` and `K` only.
* Large-temperature scale regime is `β₀ ≤ β`; `historyScales` and `witnessScales_eventually`
  derive `hR`, `hL`, `hB`, and the area inequality.
* The periodic-witness conclusion is fixed by `hmsosConditionalLocalityWitnessData`.
* Exceptional component data and its source geometry are `present`, `root`, `A`, `o`, `hA`, the
  two boundary predicates, and the badness hypothesis; connectedness is part of the defect type.
* The conclusion is the source bad-witness event at the root `x`; its scale `w` is positive.
  The old proof with explicit `hwitness`, `hsys`, and `harea` remains available as
  `hmsosConditionalLocality_badCase_of_geometric_regime`.
* No proof ingredient is a premise of this node.
-/
theorem hmsosConditionalLocality_badCase
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ β₀ : ℝ, ∃ w : ℝ, 0 < w ∧ ∀ β : ℝ, β₀ ≤ β →
      ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ (n : ℕ) →
        (((Θ₁ : ℕ) : ℝ) / (n : ℕ), ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) ∈ K →
        ∀ r : ℕ,
        ∀ (φ : PeriodicFootprintReference n Θ₁ Θ₂)
          (present : Finset (HmsosConditionalLocalityConnectedDefect n Θ₁ Θ₂))
          (root : {d : HmsosConditionalLocalityConnectedDefect n Θ₁ Θ₂ // d ∈ present})
          (A : HmsosReferenceWindow n Θ₁ Θ₂)
          (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)),
          (hA : (A : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) ⊆
            hmsosReferenceBall o (r / 2)) →
          hmsosBoundaryComponentMeetsWindow φ
            (hmsosBoundaryComponent (hmsosConditionalLocalityConnectedPresent present)
              (hmsosConditionalLocalityConnectedRoot present root)) A →
          hmsosBoundaryComponentLeavesBall φ
            (hmsosBoundaryComponent (hmsosConditionalLocalityConnectedPresent present)
              (hmsosConditionalLocalityConnectedRoot present root)) o r →
          periodicFootprintBad φ (historyBudget β)
            (hmsosBoundaryComponentUnionSupport
              (hmsosBoundaryComponent (hmsosConditionalLocalityConnectedPresent present)
                (hmsosConditionalLocalityConnectedRoot present root))) →
          ∃ x ∈ (A : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))),
            hmsosReferenceMatchingRGEdges φ ∈
              hmsosConditionalLocalityBadWitnessEvent
                hmsosConditionalLocalityWitnessData.val.1
                hmsosConditionalLocalityWitnessData.val.2
                (historyLength β) (historyRadius β) (historyBudget β)
                hmsosConditionalLocalityWitnessData.property.2.2 φ x
                (Nat.floor (w * historyRadius β * r)) := by
  classical
  let C₀ := hmsosConditionalLocalityWitnessData.val.1
  let cw := hmsosConditionalLocalityWitnessData.val.2
  have hC₀ : 0 < C₀ := hmsosConditionalLocalityWitnessData.property.1
  have hcw : 0 < cw := hmsosConditionalLocalityWitnessData.property.2.1
  have hwitness : PeriodicFootprintWitnesses C₀ cw :=
    hmsosConditionalLocalityWitnessData.property.2.2
  obtain ⟨cK, hcK, hsystole⟩ := hmsosConditionalLocality_systoleLowerBound K hK
  have hscalesEvent := TiltedIsing.Impl.Sos.historyScales C₀ hC₀
  have hareaEvent := TiltedIsing.Impl.Lozenge.witnessScales_eventually
    hC₀ hcw (by norm_num : (0 : ℝ) < 1)
  obtain ⟨bscale, hbscale⟩ := (Filter.eventually_atTop.mp hscalesEvent)
  obtain ⟨barea, hbarea⟩ := (Filter.eventually_atTop.mp hareaEvent)
  let β₀ := max bscale (max barea 1)
  let w := min (cw / 24) (C₀ ^ 2 / 96)
  have hw : 0 < w := by
    dsimp [w]
    apply lt_min
    · exact div_pos hcw (by norm_num)
    · exact div_pos (sq_pos_of_pos hC₀) (by norm_num)
  refine ⟨β₀, w, hw, ?_⟩
  intro β hβ
  let n₀ := Nat.ceil (historyRadius β / (cw * cK))
  refine ⟨n₀, ?_⟩
  intro n Θ₁ Θ₂ hn hslopes r φ present root A o hA hmeet hleaves hbad
  have hNcast : (n₀ : ℝ) ≤ (n : ℕ) := by exact_mod_cast hn
  have hceil : historyRadius β / (cw * cK) ≤ (n₀ : ℝ) := Nat.le_ceil _
  have hden : 0 < cw * cK := mul_pos hcw hcK
  have hRsysBase : historyRadius β ≤ cw * cK * (n : ℝ) := by
    calc
      historyRadius β ≤ (n : ℝ) * (cw * cK) :=
        (div_le_iff₀ hden).mp (hceil.trans hNcast)
      _ = cw * cK * (n : ℝ) := by ring
  have hsysK : cK * (n : ℝ) ≤ flatTorusSystole n Θ₁ Θ₂ :=
    hsystole n Θ₁ Θ₂ hslopes
  have hsys : historyRadius β ≤ cw * flatTorusSystole n Θ₁ Θ₂ := by
    calc
      historyRadius β ≤ cw * cK * (n : ℝ) := hRsysBase
      _ = cw * (cK * (n : ℝ)) := by ring
      _ ≤ cw * flatTorusSystole n Θ₁ Θ₂ :=
        mul_le_mul_of_nonneg_left hsysK (le_of_lt hcw)
  have hsc : 0 < β ∧ historyBudget β = (⌈Real.sqrt β⌉₊ : ℝ) ∧
      historyRadius β = (⌈β ^ (1 / 100 : ℝ)⌉₊ : ℝ) ∧
      historyLength β = (⌈β ^ (1 / 10 : ℝ)⌉₊ : ℝ) ∧
      historyThinThreshold β = β ^ (-(1 / 10 : ℝ)) ∧
      2 ≤ historyRadius β ∧ C₀ * historyRadius β ^ 2 ≤ historyLength β ∧
      C₀ * historyLength β ≤ historyBudget β := by
    exact hbscale β (le_trans (le_max_left bscale (max barea 1)) hβ)
  have hareaSc := hbarea β
    (le_trans (le_max_left barea 1) (le_max_right bscale (max barea 1)) |>.trans hβ)
  rcases hsc with ⟨hβpos, hbudget, hradius, hlength, _, hR, hL, hB⟩
  rcases hareaSc with ⟨_, _, _, _, _, _, _, _, harea⟩
  have hbudgetEq : historyBudget β = TiltedIsing.Impl.Lozenge.witnessBudget β := by
    unfold historyBudget TiltedIsing.Impl.Lozenge.witnessBudget
      TiltedIsing.Impl.Lozenge.witnessPowerScale
    rw [Real.sqrt_eq_rpow]
  have hlengthEq : historyLength β = TiltedIsing.Impl.Lozenge.witnessLength β := rfl
  have hradiusEq : historyRadius β = TiltedIsing.Impl.Lozenge.witnessRadius β := rfl
  have hareaFinal : C₀ * historyLength β / historyBudget β ≤
      cw / historyRadius β ^ 2 := by
    calc
      C₀ * historyLength β / historyBudget β =
          C₀ * TiltedIsing.Impl.Lozenge.witnessLength β /
            TiltedIsing.Impl.Lozenge.witnessBudget β := by rw [hlengthEq, hbudgetEq]
      _ ≤ cw / TiltedIsing.Impl.Lozenge.witnessRadius β ^ 2 := by
        change TiltedIsing.Impl.Lozenge.witnessDelta C₀ β ≤ _
        exact harea
      _ = cw / historyRadius β ^ 2 := by rw [← hradiusEq]
  let present' := hmsosConditionalLocalityConnectedPresent present
  let root' := hmsosConditionalLocalityConnectedRoot present root
  have hsupport := hmsosConditionalLocalityConnectedPresent_supportConnected present
  have hpoint := hmsosConditionalLocality_badCase_of_geometric_regime
    C₀ cw (historyLength β) (historyRadius β) (historyBudget β)
    hC₀ hcw hR hL hB hsys hwitness φ present' root' hsupport A o r hA hmeet hleaves hbad
    hareaFinal
  rcases hpoint with ⟨_, x, hxA, _, _, _, _, _, _, hevent⟩
  refine ⟨x, hxA, ?_⟩
  change ∃ hR' hL' hB' hsys',
    hmsosReferenceMatchingRGEdges φ ∈
      hmsosBadWitnessEvent C₀ cw (historyLength β) (historyRadius β)
        (historyBudget β) hR' hL' hB' hsys' hwitness φ x
        (Nat.floor (w * historyRadius β * r))
  exact ⟨hR, hL, hB, hsys, hevent⟩

/-!
* `K` and `hK` fix the standing compact positive-slope regime.
* `β₀` fixes the scale threshold; `w > 0` is the permissible witness constant.
* The threshold `n₀` is selected before all radii and is independent of `r`; it depends on
  `β` and the systole constant from `K` only.
* The period parameters obey `n₀ ≤ n` and slope membership in `K`.
* The reference, component, window, and geometric clauses are the pointwise source data.
* The conclusion gives a bad witness containing a point of `A`, with the proof-only scale
  hypotheses hidden by `hmsosConditionalLocalityBadWitnessEvent`.
-/

end TiltedIsing.Impl.Hmsos

end
