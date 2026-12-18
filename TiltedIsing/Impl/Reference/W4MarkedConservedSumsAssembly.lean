-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4MarkedWickSmall
public import TiltedIsing.Impl.Reference.W4MarkedLatticeBridge
public import TiltedIsing.Impl.Reference.W4MarkedContactIdent
public import TiltedIsing.Impl.Reference.W4MarkedPlaneTrim
public import TiltedIsing.Impl.Reference.W4MarkedZeroMomentumRows
public import TiltedIsing.Impl.Reference.W4MarkedB1Statements
import Mathlib.Tactic

/-! # The marked conserved sums on small members

`packet7W4_markedConservedSumsSmall_of_zeroMode` assembles the plane label sum of the actual
first-shell rows (`packet7W4_markedShellRows_labelSum_small`), the lattice step
(`firstShellMarkedConservedSums_of_planeLabelSum`) and the contact identification
(`markedContact_identification`), with the zero-mode bilinear of `markedFlow ... 1 1` on small
members (`Packet7W4MarkedZeroModeBilinearSmall`) as the only premise.  The marked B1 is proved
inside the plane label sum, so `Packet7W4MarkedConservedSumsOfB1Small` follows. -/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters
  TiltedIsing.Impl.Grassmann TwoBlock TiltedIsing.Impl.RG.Weak51

/-- A marked trim acts on a label of degree two. -/
theorem NativePositionTrim.IsMarked.degree_eq_two {f m : ℕ} {dirs : Fin f → List (Fin 2)}
    (T : NativePositionTrim f m dirs) (h : T.IsMarked) : f = 2 := by
  cases T with
  | marked hf _ _ => exact hf
  | keep _ => exact (h : False).elim
  | quadratic _ _ _ => exact (h : False).elim
  | slope _ _ _ => exact (h : False).elim
  | quartic _ _ _ => exact (h : False).elim

/-- The constant removed by the marked trim vanishes at every number of slots other than two. -/
theorem markedTrimLoc_eq_zero_of_ne_two (D : AdaptedInfraredCutoffData) {I : Type*}
    (deg : I → ℕ) (col : ∀ ℓ, Fin (deg ℓ) → Bool × Bool) (dirs : ∀ ℓ, Fin (deg ℓ) → List (Fin 2))
    (M : ∀ ℓ, VectorMeasure ((Fin (deg ℓ) ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (trim : ∀ ℓ, NativePositionTrim (deg ℓ) 1 (dirs ℓ)) (N : ℕ) (hN : N ≠ 2) (ℓ : I)
    (β : Fin N → Fin 4) : markedTrimLoc D deg col dirs M trim N ℓ β = 0 := by
  unfold markedTrimLoc
  by_cases hm : (trim ℓ).IsMarked
  · rw [if_pos hm, dif_neg (fun h => hN (h.symm.trans (NativePositionTrim.IsMarked.degree_eq_two (trim ℓ) hm)))]
  · rw [if_neg hm]

/-- **The marked conserved sums on small members from the zero-mode bilinear.**  The zero-mode
bilinear of `markedFlow ... 1 1` on small members gives the marked first-shell conserved sums on
small members, with the same guards. -/
theorem packet7W4_markedConservedSumsSmall_of_zeroMode (support : ℝ)
    (hR2 : Packet7W4MarkedZeroModeBilinearSmall support) :
    Packet7W4MarkedConservedSumsSmall support := by
  classical
  by_cases hsupport : 0 < support
  swap
  · refine ⟨1, one_pos, fun W s b P _ => ?_⟩
    exact absurd ((mul_pos_iff_of_pos_right s.2).mp (P.d_eq ▸ P.d_pos)) hsupport
  obtain ⟨S1, hS1, H1⟩ := packet7W4_markedShellRows_labelSum_small support hsupport
  obtain ⟨S2, hS2, H2⟩ := hR2
  refine ⟨min S1 S2, lt_min hS1 hS2, fun W s b P hs => ?_⟩
  obtain ⟨ε1, r1, hε1, hr1, F1⟩ := H1 W s b P (hs.trans (min_le_left _ _))
  obtain ⟨ε2, r2, hε2, hr2, F2⟩ := H2 W s b P (hs.trans (min_le_right _ _))
  refine ⟨min ε1 ε2, min r1 r2, lt_min hε1 hε2, lt_min hr1 hr2, fun i g hg hq => ?_⟩
  have hg1 : ‖g‖ < r1 := lt_of_lt_of_le hg (min_le_left _ _)
  have hg2 : ‖g‖ < r2 := lt_of_lt_of_le hg (min_le_right _ _)
  have hq1 := hq.trans (min_le_left ε1 ε2)
  have hq2 := hq.trans (min_le_right ε1 ε2)
  have hLS := F1 i g hg1 hq1
  have hZ := F2 i g hg2 hq2
  unfold Packet7W4MarkedConservedSums
  intro G B b₀ Y
  let U := packet7W1SelectedCombinedPlaneSeed G g 1 (packet7W4OrdinaryZeroWords P i g)
  let rows := nativePositionMarkedUntrimmedRows B.2 G g 0 U
  let pc : ∀ m, NativePositionLocalLabel m → ℂ :=
    Fin.cases (motive := fun x => NativePositionLocalLabel x → ℂ)
      (nativePositionPrescribedContacts G g 1 1 0) (fun _ _ => 0)
  let T : ∀ n : ℕ, (Fin (n + 2) → Fin 4) → ℂ := fun n β =>
    (packet7C3SeedPhysicalFactor G (n + 2) : ℂ) * b₀ *
      ∑' ℓ, markedTrimLoc G (nativePositionMarkedUntrimmedDegree B.2)
        (nativePositionMarkedUntrimmedColors B.2) (nativePositionMarkedUntrimmedDirections B.2)
        rows (nativePositionMarkedUntrimmedTrim B.2) (n + 2) ℓ β
  have hT0 : ∀ (n : ℕ) (β : Fin (n + 2) → Fin 4), n ≠ 0 → T n β = 0 := by
    intro n β hn
    have h0 : (fun ℓ => markedTrimLoc G (nativePositionMarkedUntrimmedDegree B.2)
        (nativePositionMarkedUntrimmedColors B.2) (nativePositionMarkedUntrimmedDirections B.2)
        rows (nativePositionMarkedUntrimmedTrim B.2) (n + 2) ℓ β) = fun _ => 0 :=
      funext fun ℓ => markedTrimLoc_eq_zero_of_ne_two _ _ _ _ _ _ _ (by omega) _ _
    show (packet7C3SeedPhysicalFactor G (n + 2) : ℂ) * b₀ * ∑' ℓ, markedTrimLoc G _ _ _ _ _ _ ℓ β = 0
    rw [h0, tsum_zero, mul_zero]
  have hs0 : 0 < infraredScale G.shell 0 := by
    unfold infraredScale
    simpa using G.shell.dStar.property
  have hTz : ∀ β : Fin 2 → Fin 4, (∑ k, referenceFlavorCharge (β k)) = 0 →
      T 0 β = (markedFlow G (selectedOrdinaryUVEndpoint P i) (markedUVRaw G) g 1 1).symbol 1 β
        (fun _ => 0) := by
    intro β hβ
    have h1 := hLS 0 β (fun _ => 0) (fun k => by simpa [momentumNorm] using hs0)
      (by rw [infraredPhysicalMomenta_sum_of_neutral _ β _ hβ]; simp)
    have h2 := packet7W4_markedPlaneRows_hasSum_zero_momentum B G g b₀
      (packet7C3SeedPhysicalFactor G (0 + 2) : ℂ) (n := 0) rfl U pc (fun _ => rfl) β
    exact (sub_eq_zero.mp (h1.unique h2)).symm
  refine firstShellMarkedConservedSums_of_planeLabelSum B G _ _ _ _ T
    (fun d β p h1 h2 => hLS d β p h1 h2) ?_
  exact markedContact_identification G g _ _ T hT0 hTz (fun w => hZ w)

/-- **`Packet7W4MarkedConservedSumsOfB1Small`.**  The implication from marked B1 and the zero-mode
bilinear on small members to the marked conserved sums on small members holds.  The marked B1
hypothesis is not used: it is re-proved inside the plane label sum. -/
theorem packet7W4_markedConservedSumsOfB1Small (support : ℝ) :
    Packet7W4MarkedConservedSumsOfB1Small support :=
  fun _ hR2 => packet7W4_markedConservedSumsSmall_of_zeroMode support hR2

end TiltedIsing.Impl.Reference.Packet7R1
