-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceMarkedTrackSymbol
public import TiltedIsing.Impl.RG.PlaneShellCard
public import TiltedIsing.Impl.Reference.MarkedUVPositionBridge
import TiltedIsing.Impl.Reference.NativeComplexDisc

/-! # The compact lattice seed symbol in calibrated native track units -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open MeasureTheory TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51

private theorem markedUVLeaf_calibrate (D : AdaptedInfraredCutoffData) (g : ℝ) (w : ℤˣ)
    (l : MarkedUVPositionIndex 1) (a d : ℂ) :
    let L := markedUVPositionLabels D w
    (a / packet9InitialDensity D g w * d^(L.degree 1 l / 2)) •
        (markedUVPositionSeed D g w 1 l).map (fermionRestrict (L.degree 1 l) 1) =
      (a * d^(L.degree 1 l / 2)) •
        (selectedMarkedUVPositionSeed D g w 1 l).map (fermionRestrict (L.degree 1 l) 1) := by
  intro L
  rw [selectedMarkedUVPositionSeed, VectorMeasure.map_smul, smul_smul]
  congr 1
  rw [packet9InitialDensity, ← packet7C3ComplexOutgoingDensity_real]
  ring

private theorem markedUVLabelTerm_calibrated
    (D : AdaptedInfraredCutoffData) (g : ℝ) (a : Bool → ℂ)
    (n : ℕ) (β : Fin n → Fin 4) (p : Fin n → ℝ × ℝ) :
    let w (χ : Bool) : ℤˣ := if χ then 1 else -1
    let I := Bool × MarkedUVPositionIndex 1
    let d := (nativeDivisor D g 0)⁻¹
    let deg (l : I) := (markedUVPositionLabels D (w l.1)).degree 1 l.2
    let col (l : I) := (markedUVPositionLabels D (w l.1)).colors 1 l.2
    let dirs (l : I) := (markedUVPositionLabels D (w l.1)).directions 1 l.2
    let U (l : I) := (a l.1 / packet9InitialDensity D g (w l.1) * d^(deg l/2)) •
      (markedUVPositionSeed D g (w l.1) 1 l.2).map (fermionRestrict (deg l) 1)
    let L (χ : Bool) := markedUVPositionLabels D (w χ)
    let Y (χ : Bool) : NativePositionWords (L χ) := fun m l =>
      (a χ * d^((L χ).degree m l / 2)) • selectedMarkedUVPositionSeed D g (w χ) m l
    let next := nativePositionSumWordLabels (L false) (L true)
    let V := nativePositionSumWords (Y false) (Y true)
    let E := Equiv.boolProdEquivSum (MarkedUVPositionIndex 1)
    ∀ l : I, planeLabelTerm D (next.degree 1) (next.colors 1) (next.directions 1)
      (markedPush (next.degree 1) (V 1)) n (E l) β p = planeLabelTerm D deg col dirs U n l β p := by
  intro w I d deg col dirs U L Y next V E
  rintro ⟨χ,l⟩
  cases χ
  · have he : U (false,l) = ((Y false 1 l).map (fermionRestrict (deg (false,l)) 1)) := by
      simp only [Y, VectorMeasure.map_smul]
      exact markedUVLeaf_calibrate D g (-1) l (a false) d
    simp only [E, Equiv.boolProdEquivSum, Bool.false_eq_true,
      ite_false, next, L, V, planeLabelTerm, nativePositionSumWordLabels, nativePositionSumWords,
      markedPush, Sum.elim_inl, deg, col, dirs, he] <;> rfl
  · have he : U (true,l) = ((Y true 1 l).map (fermionRestrict (deg (true,l)) 1)) := by
      simp only [Y, VectorMeasure.map_smul]
      exact markedUVLeaf_calibrate D g 1 l (a true) d
    simp only [E, Equiv.boolProdEquivSum, ite_true,
      next, L, V, planeLabelTerm, nativePositionSumWordLabels, nativePositionSumWords,
      markedPush, Sum.elim_inr, deg, col, dirs, he] <;> rfl

private theorem hasSum_reindex_calibrated {I J : Type*} (E : I ≃ J)
    (F : I → ℂ) (G : J → ℂ) (x : ℂ) (he : ∀ l, G (E l) = F l) (h : HasSum F x) :
    HasSum G x := E.hasSum_iff.mp (h.congr_fun he)

/-- The compact seed invariant transfers to the two calibrated native
UV columns with the same incoming field divisor and signed edge weights. -/
theorem routeB_canonicalMarkedSeed_symbol_of_compactMarginal
    (D : AdaptedInfraredCutoffData) (g : ℝ) (a : Bool → ℂ) (J : JetKernel D.shell.p) :
    let w (χ : Bool) : ℤˣ := if χ then 1 else -1
    let I := Bool × MarkedUVPositionIndex 1
    let d := (nativeDivisor D g 0)⁻¹
    let c (f : ℕ) := (packet7C3SeedPhysicalFactor D f : ℂ)
    let deg (l : I) := (markedUVPositionLabels D (w l.1)).degree 1 l.2
    let col (l : I) := (markedUVPositionLabels D (w l.1)).colors 1 l.2
    let dirs (l : I) := (markedUVPositionLabels D (w l.1)).directions 1 l.2
    let U (l : I) := (a l.1 / packet9InitialDensity D g (w l.1) * d^(deg l/2)) •
      (markedUVPositionSeed D g (w l.1) 1 l.2).map (fermionRestrict (deg l) 1)
    let L (χ : Bool) := markedUVPositionLabels D (w χ)
    let Y (χ : Bool) : NativePositionWords (L χ) := fun m l =>
      (a χ * d^((L χ).degree m l / 2)) • selectedMarkedUVPositionSeed D g (w χ) m l
    let next := nativePositionSumWordLabels (L false) (L true)
    let V := nativePositionSumWords (Y false) (Y true)
    PlaneLeafSymbolInv D deg col dirs U 0 c J →
    PlaneLeafSymbolInv D (next.degree 1) (next.colors 1) (next.directions 1)
      (markedPush (next.degree 1) (V 1)) 0 c J := by
  intro w I d c deg col dirs U L Y next V h n β p hP hMom
  let E := Equiv.boolProdEquivSum (MarkedUVPositionIndex 1)
  let F (l : I) := c (n+2) * planeLabelTerm D deg col dirs U (n+2) l β p
  let G (l : MarkedUVPositionIndex 1 ⊕ MarkedUVPositionIndex 1) := c (n+2) *
    planeLabelTerm D (next.degree 1) (next.colors 1) (next.directions 1)
      (markedPush (next.degree 1) (V 1)) (n+2) l β p
  change HasSum G (J.symbol (n+1) β p)
  have hF : HasSum F (J.symbol (n+1) β p) := h n β p hP hMom
  have he (l : I) : G (E l) = F l :=
    congrArg (c (n+2) * ·) (markedUVLabelTerm_calibrated D g a (n+2) β p l)
  exact hasSum_reindex_calibrated E F G _ he hF

end TiltedIsing.Impl.Reference.Packet7R1
