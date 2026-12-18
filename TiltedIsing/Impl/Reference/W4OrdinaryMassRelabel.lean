-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4OrdinaryContactRelabel
public import TiltedIsing.Impl.Reference.LabelledComparisonNorm

/-! # Reindexing the ordinary depth-one shell comparison -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- A bijective relabeling of the ordinary shell preserves the torus–plane
difference mass, including the signed kinetic-subtracted torus contacts. -/
theorem nativePositionOrdinaryShell_differenceMass_pullback
    {I J : Fin 2 → Type*} (A : NativePositionWordLabels J) (e : ∀ m, I m → J m)
    (he : Function.Bijective (e 0))
    (hShell : Function.Bijective (nativePositionShellLabelMap A e (C := NativePositionLocalLabel) (m := 0)))
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L κ ρ : ℝ)
    (U V : NativePositionWords A) (a : ∀ m, NativePositionLocalLabel m → ℂ)
    [Fact (0 < (packet7InitialRadius D / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius D / 2) * L))] :
    let B := A.pullback e
    let T := (packet7InitialRadius D / 2) * L
    let r := ((2 : ℝ)^j)⁻¹ / 2
    let labels := nativePositionShellWordLabels A nativePositionLocalWordLabels
    let labels' := nativePositionShellWordLabels B nativePositionLocalWordLabels
    nativeJetFamilyMassAt (labels.degree 0) T κ ρ r r (labels.directions 0)
      (nativePositionShellRowsT_withContacts A D g j L U 0 -
        nativePositionShellRowsP A nativePositionLocalWordLabels D g j V a 0) =
    nativeJetFamilyMassAt (labels'.degree 0) T κ ρ r r (labels'.directions 0)
      (nativePositionShellRowsT_withContacts B D g j L (fun m i => U m (e m i)) 0 -
        nativePositionShellRowsP B nativePositionLocalWordLabels D g j (fun m i => V m (e m i)) a 0) := by
  intro B T r labels labels'
  unfold nativeJetFamilyMassAt
  split
  · rename_i hT
    letI : Fact (0 < r*T) := ⟨hT⟩
    let eqv := Equiv.ofBijective (nativePositionShellLabelMap A e (C := NativePositionLocalLabel)
      (m := 0)) hShell
    unfold nativeJetFamilyMass
    refine (eqv.tsum_eq _).symm.trans (tsum_congr ?_)
    intro l
    have hMap : eqv l = nativePositionShellLabelMap A e (C := NativePositionLocalLabel) l := rfl
    rw [hMap]
    have hP := nativePositionShellCoefficients_map_apply A e nativePositionLocalWordLabels
      (nativePositionShellGeometryP D g j) nativePositionTrimGeometryP (nativeDivisor D g j)
      ((packet7C3NativeOrdinaryHistory D g).normalization j) V
      (nativePositionContactAtoms nativePositionLocalWordLabels a) l
    have hU := nativePositionShellRowsT_withContacts_zero_pullback A e he D g j L U l
    change HEq (nativePositionShellRowsP A nativePositionLocalWordLabels D g j V a 0
      (nativePositionShellLabelMap A e l))
      (nativePositionShellRowsP B nativePositionLocalWordLabels D g j (fun m i => V m (e m i)) a 0 l) at hP
    cases l <;> simp only [nativePositionShellLabelMap, Pi.sub_apply] at hU hP ⊢ <;>
      rw [eq_of_heq hU, eq_of_heq hP] <;> rfl
  · rfl

end TiltedIsing.Impl.Reference.Packet7R1
