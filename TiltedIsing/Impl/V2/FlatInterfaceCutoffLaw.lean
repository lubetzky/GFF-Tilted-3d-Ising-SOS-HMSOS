-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.FlatInterfaceCutoffCount
public import TiltedIsing.Impl.Transfer.InterfaceTheoremConditional
public import TiltedIsing.Impl.Transfer.PhysicalInterfaceEnergyMoment
public import TiltedIsing.Impl.Interface.InterfacePerturbationInstance
import all TiltedIsing.Impl.Transfer.PhysicalInterfaceBand
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic

/-! # Rooted representation of the flat-wall law -/

@[expose] public section

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Transfer
open scoped Classical ENNReal

namespace TiltedIsing.V2

local notation "Height" => (ℤ × ℤ → ℤ)

/-- The flat-wall shifts of one rooted physical interface. -/
abbrev FlatInterfaceShifts {n Θ₁ Θ₂ : ℕ+}
    (I : PhysicalInterfaceRoot n Θ₁ Θ₂) (M : ℕ) :=
  {k : PhysicalInterfaceBandShifts I (flatEnvelope Θ₁ Θ₂ M) //
    FlatWalls n Θ₁ Θ₂ M (interfaceVerticalTranslate I.1.1 k.1)}

/-- Bubble-free configurations in the flat-wall carrier, with the frozen enclosing cutoff. -/
abbrev FlatInterfaceLawCarrier (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :=
  {σ : InterfaceCylinderConfig n Θ₁ Θ₂ (flatEnvelope Θ₁ Θ₂ M) //
    σ ∈ flatConfigs n Θ₁ Θ₂ M ∧
      TiltedIsing.IsBubbleFree n Θ₁ Θ₂ (flatEnvelope Θ₁ Θ₂ M) σ.1}

/-- A bubble-free finite tilted configuration carrying the additional flat-wall condition. -/
abbrev FlatWallBubbleFreeConfig (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :=
  {J : BubbleFreeInterfaceConfig n Θ₁ Θ₂ (flatEnvelope Θ₁ Θ₂ M) //
    FlatWalls n Θ₁ Θ₂ M J.1.1}

/-- The law carrier is the same finite bubble-free spin space, with its conditions reordered. -/
def flatInterfaceLawCarrierEquiv (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    FlatInterfaceLawCarrier n Θ₁ Θ₂ M ≃ FlatWallBubbleFreeConfig n Θ₁ Θ₂ M where
  toFun σ := by
    refine ⟨⟨σ.1, σ.2.2⟩, ?_⟩
    change FlatWalls n Θ₁ Θ₂ M σ.1.1
    exact σ.2.1
  invFun J := by
    refine ⟨J.1.1, ?_⟩
    constructor
    · change FlatWalls n Θ₁ Θ₂ M J.1.1.1
      exact J.2
    · exact J.1.2
  left_inv σ := by
    apply Subtype.ext
    rfl
  right_inv J := by
    apply Subtype.ext
    apply Subtype.ext
    rfl

private theorem flatInterfaceShifts_finite {n Θ₁ Θ₂ : ℕ+}
    (I : PhysicalInterfaceRoot n Θ₁ Θ₂) (M : ℕ) :
    {k : ℤ | FlatInterfaceFitsWalls n Θ₁ Θ₂ I.1.1 M k}.Finite := by
  obtain ⟨N, hN, hNB⟩ := I.1.2
  obtain ⟨d, hd, hd'⟩ := exists_vertical_crossing n Θ₁ Θ₂ N I.1.1 hN
  apply (Finset.finite_toSet _).subset
  refine Set.Subset.trans ?_
    (interfaceBandShifts_subset_interval n Θ₁ Θ₂ I.1.1
      (M + flatInterfaceTranslateMargin Θ₁ Θ₂) d hd hd')
  intro k hk
  exact (flatInterfaceFitsWalls_imp_outerTiltedFit n Θ₁ Θ₂ M I.1.1 k hk)

/-- Reindex flat-wall configurations by their rooted interface and admissible flat translate. -/
noncomputable def flatWallBubbleFreeConfigEquiv (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    FlatWallBubbleFreeConfig n Θ₁ Θ₂ M ≃
      Σ I : PhysicalInterfaceRoot n Θ₁ Θ₂, FlatInterfaceShifts I M := by
  let e := physicalInterfaceBandEquiv n Θ₁ Θ₂ (flatEnvelope Θ₁ Θ₂ M)
  let P := fun J : BubbleFreeInterfaceConfig n Θ₁ Θ₂ (flatEnvelope Θ₁ Θ₂ M) =>
    FlatWalls n Θ₁ Θ₂ M J.1.1
  let Q := fun p : Σ I : PhysicalInterfaceRoot n Θ₁ Θ₂,
      PhysicalInterfaceBandShifts I (flatEnvelope Θ₁ Θ₂ M) =>
    True ∧ FlatWalls n Θ₁ Θ₂ M (interfaceVerticalTranslate p.1.1.1 p.2.1)
  have hPQ (J : BubbleFreeInterfaceConfig n Θ₁ Θ₂ (flatEnvelope Θ₁ Θ₂ M)) :
      P J ↔ Q (e J) := by
    let p := e J
    have hspin : interfaceVerticalTranslate p.1.1.1 p.2.1 = J.1.1 := by
      calc
        _ = (physicalInterfaceBandOfShift p.1 p.2).1.1 :=
          (physicalInterfaceBandOfShift_val p.1 p.2).symm
        _ = J.1.1 := congrArg (fun K : BubbleFreeInterfaceConfig n Θ₁ Θ₂
          (flatEnvelope Θ₁ Θ₂ M) => K.1.1) (e.left_inv J)
    constructor
    · intro h
      refine ⟨True.intro, ?_⟩
      rw [hspin]
      exact h
    · intro h
      dsimp [P, Q] at h ⊢
      rw [hspin] at h
      exact h.2
  let e₀ := Equiv.subtypeEquiv e hPQ
  let e₁ := Equiv.subtypeSigmaEquivSigma
    (p := fun _ : PhysicalInterfaceRoot n Θ₁ Θ₂ => True)
    (q := fun (I : PhysicalInterfaceRoot n Θ₁ Θ₂)
        (k : PhysicalInterfaceBandShifts I (flatEnvelope Θ₁ Θ₂ M)) =>
      FlatWalls n Θ₁ Θ₂ M (interfaceVerticalTranslate I.1.1 k.1))
  let e₂ := Equiv.sigmaCongrLeft
    (β := fun I : PhysicalInterfaceRoot n Θ₁ Θ₂ => FlatInterfaceShifts I M)
    (Equiv.subtypeUnivEquiv (fun _ : PhysicalInterfaceRoot n Θ₁ Θ₂ => True.intro))
  exact e₀.trans (e₁.trans e₂)

private def flatInterfaceShiftsEquivRaw {n Θ₁ Θ₂ : ℕ+}
    (I : PhysicalInterfaceRoot n Θ₁ Θ₂) (M : ℕ) :
    FlatInterfaceShifts I M ≃
      {k : ℤ // FlatInterfaceFitsWalls n Θ₁ Θ₂ I.1.1 M k} where
  toFun k := ⟨k.1.1, k.2⟩
  invFun k := ⟨⟨k.1,
    flatInterfaceFitsWalls_imp_outerTiltedFit n Θ₁ Θ₂ M I.1.1 k.1 k.2⟩, k.2⟩
  left_inv k := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv k := by
    apply Subtype.ext
    rfl

theorem flatInterfaceShifts_natCard {n Θ₁ Θ₂ : ℕ+}
    (I : PhysicalInterfaceRoot n Θ₁ Θ₂) (M : ℕ) :
    Nat.card (FlatInterfaceShifts I M) =
      flatInterfaceTranslateCount n Θ₁ Θ₂ I.1.1 M := by
  rw [Nat.card_congr (flatInterfaceShiftsEquivRaw I M)]
  change Nat.card ({k : ℤ | FlatInterfaceFitsWalls n Θ₁ Θ₂ I.1.1 M k}) =
    ({k : ℤ | FlatInterfaceFitsWalls n Θ₁ Θ₂ I.1.1 M k} : Set ℤ).ncard
  exact Nat.card_coe_set_eq _

end TiltedIsing.V2

end
