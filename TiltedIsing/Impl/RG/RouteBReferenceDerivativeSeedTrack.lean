-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSelectedDerivativeSeed
public import TiltedIsing.Impl.Reference.PlaneShiftBoundaryLabels
import TiltedIsing.Impl.Reference.NativeSuccessorMassReadout
import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledInput

/-! # A common native track carrier for the ordinary derivative seed -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
  TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- A bare ordinary seed word retains its even field degree, its positive
bare order indexed from one, and its ordered colours. -/
abbrev Packet9RouteBBareSeedIndex :=
  Σ f : {f : ℕ // 2 ≤ f ∧ Even f}, ℕ × (Fin f.val → Bool × Bool)

/-- Only the ordinary sector bears positive bare seed orders. -/
abbrev packet9RouteBBareSeedSector : Fin 2 → Type := Fin.cases Packet9RouteBBareSeedIndex (fun _ => PEmpty)

/-- Bare words carry their original colours and zero derivative order. -/
@[expose] def packet9RouteBBareSeedLabels : NativePositionWordLabels packet9RouteBBareSeedSector := by
  let deg : ∀ m, packet9RouteBBareSeedSector m → ℕ := Fin.cases (motive := fun m => packet9RouteBBareSeedSector m → ℕ)
    (fun v => v.1.val) (fun _ e => PEmpty.elim e)
  refine ⟨deg, ?_, fun _ _ _ => [], ?_, ?_⟩
  · exact Fin.cases (motive := fun m => ∀ v : packet9RouteBBareSeedSector m, Fin (deg m v) → Bool × Bool)
      (fun v => v.2.2) (fun _ e => PEmpty.elim e)
  · exact Fin.cases (motive := fun m => ∀ v : packet9RouteBBareSeedSector m, Even (deg m v))
      (fun v => v.1.property.2) (fun _ e => PEmpty.elim e)
  · exact Fin.cases (motive := fun m => ∀ v : packet9RouteBBareSeedSector m, 0 < deg m v)
      (fun v => zero_lt_two.trans_le v.1.property.1) (fun _ e => PEmpty.elim e)

/-- Both ordinary tracks use one carrier with the cutoff orders and the
ordered local contact labels. Only the kinetic derivative labels can
carry a nonzero contact at depth zero. -/
@[expose] def packet9RouteBDerivativeSeedBase :
    Σ I : Fin 2 → Type, NativePositionWordLabels I :=
  ⟨_,nativePositionSumWordLabels packet9RouteBBareSeedLabels nativePositionLocalWordLabels⟩

/-- The two depth-zero tracks are formed with the same signed kinetic
Diracs. The input supplies the normalized bare measures. -/
@[expose] noncomputable def packet9RouteBDerivativeSeedWords
    (D : AdaptedInfraredCutoffData) (g : ℂ)
    (B : (v : Packet9RouteBBareSeedIndex) →
      VectorMeasure ((Fin v.1.val ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    NativePositionWords packet9RouteBDerivativeSeedBase.2 :=
  nativePositionSumWords
    (Fin.cases (motive := fun m => ∀ v : packet9RouteBBareSeedSector m,
      VectorMeasure ((Fin (packet9RouteBBareSeedLabels.degree m v) ⊕ Fin m.val) → ℝ × ℝ) ℂ)
      B (fun _ e => PEmpty.elim e))
    (Fin.cases (motive := fun m => ∀ l : NativePositionLocalLabel m,
      VectorMeasure ((Fin (nativePositionLocalWordLabels.degree m l) ⊕ Fin m.val) → ℝ × ℝ) ℂ)
      (fun l => VectorMeasure.dirac 0 (-nativePositionKineticContacts D g 0 0 l)) (fun _ _ => 0))

/-- Every seed label is within the derivative-degree restriction of the
arbitrary-base receiving induction. -/
theorem packet9RouteB_derivativeSeedBase_directions_le_two
    (m : Fin 2) (l : packet9RouteBDerivativeSeedBase.1 m)
    (k : Fin (packet9RouteBDerivativeSeedBase.2.degree m l)) :
    (packet9RouteBDerivativeSeedBase.2.directions m l k).length ≤ 2 := by
  change packet9RouteBBareSeedSector m ⊕ NativePositionLocalLabel m at l
  cases l with
  | inl v => exact Nat.zero_le _
  | inr v => exact nativePositionLocalWordLabels_directions_length_le_two m v k

/-- The signed difference of the paired seeds charges only the normalized
bare rows. This identity keeps the original depth-zero field and spatial
prices and cancels each local term before taking variation. -/
theorem packet9RouteB_derivativeSeedTrack_mass_sub
    (D : AdaptedInfraredCutoffData) (g : ℂ) (T κ ρ : ℝ) (hT : 0 < T)
    (A B : (v : Packet9RouteBBareSeedIndex) →
      VectorMeasure ((Fin v.1.val ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    let base := packet9RouteBDerivativeSeedBase
    let U := packet9RouteBDerivativeSeedWords D g A
    let V := packet9RouteBDerivativeSeedWords D g B
    letI : Fact (0 < T) := ⟨hT⟩
    nativeJetFamilyMassAt (base.2.degree 0) T κ ρ 1 1 (base.2.directions 0) (U 0 - V 0) =
      ∑' v : Packet9RouteBBareSeedIndex, ENNReal.ofReal (ρ^v.1.val) *
        ∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂(A v - B v).variation := by
  classical
  intro base U V
  let : Fact (0 < T) := ⟨hT⟩
  have hT' : 0 < 1*T := by simpa only [one_mul] using hT
  let : Fact (0 < 1*T) := ⟨hT'⟩
  let L := packet9RouteBDerivativeSeedBase.2
  let Z := (U 0 - V 0)
  let mass (l : Packet9RouteBBareSeedIndex ⊕ NativePositionLocalLabel 0) :=
    nativeJetMass T κ ρ 1 1 (L.directions 0 l) (Z l)
  rw [nativeJetFamilyMassAt, dite_eq_left hT']
  change (∑' l, mass l) = _
  rw [Summable.tsum_sum (f := mass) ENNReal.summable ENNReal.summable]
  have hAtoms (l : NativePositionLocalLabel 0) : mass (.inr l) = 0 := by
    have hZ : Z (.inr l) = 0 := sub_self _
    calc
      mass (.inr l) = nativeJetMass T κ ρ 1 1 (L.directions 0 (.inr l))
          (0 : VectorMeasure ((Fin (L.degree 0 (.inr l)) ⊕ Fin 0) → ℝ × ℝ) ℂ) :=
        congrArg (nativeJetMass T κ ρ 1 1 (L.directions 0 (.inr l))) hZ
      _ = 0 := by
        simp only [nativeJetMass, VectorMeasure.variation_zero, lintegral_zero_measure, mul_zero]
  simp only [hAtoms, tsum_zero, add_zero]
  apply tsum_congr
  intro v
  have hZ : Z (.inl v) = A v - B v := rfl
  calc
    mass (.inl v) = nativeJetMass T κ ρ 1 1 (fun _ => []) (A v - B v) :=
      congrArg (nativeJetMass T κ ρ 1 1 (fun _ => [])) hZ
    _ = _ := by simp only [nativeJetMass, Real.sqrt_one, one_pow, mul_one, div_one, one_smul, one_mul]

end TiltedIsing.Impl.Reference.Packet7R1
