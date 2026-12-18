-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSelectedPhysicalLogOrdersOnShortLag
public import TiltedIsing.Impl.RG.RouteBRestoredLogOrdersFromSelected

/-! # Transfer of tested-order equalities to the physical producer's witnesses

Any witness pair `(V,Y)` of the body of `RouteBPhysicalLogOrdersOn` (the two limits at the
common period ratio `Z i g j`) has the same tested plane orders as the producer's chosen
witness: both are the unique limits of the same window orders. -/

public section

open Filter MeasureTheory
open scoped SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- The body of `RouteBPhysicalLogOrdersOn` at one depth, marked arity and ratio history. -/
@[expose] def RouteBPhysicalWitnessAt (D : AdaptedInfraredCutoffData) (g : ℝ)
    (Zg : ℕ → ℝ → ℂ) (j m : ℕ) (hm : 0 < m)
    (V : ℝ → SelectedPlaneWords) (Y : SelectedPlaneWords) : Prop :=
  ∀ (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (band : ℝ), Packet9FourierSupportedIn band J →
      let anchor : Fin m := ⟨m-1,Nat.sub_lt hm Nat.zero_lt_one⟩
      let F := packet9BareProfileFourier J (packet9InitialDensity D g)
      let logOrder (L : ℝ) (hL : 0 < L) (N n : ℕ) :=
        gmt20MixedDerivative (routeBWindowShellLogOrder ⟨D,L,hL,N⟩ g F j n)
      let periodOrder := routeBMarkedTestedPeriodOrder D anchor J j (Zg j) V
      ∃ δ B : ℝ, Packet9SignedShellUniformRatioBall D g J j δ B ∧
      ∃ bound : ℕ → ℝ, Summable bound ∧
        (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
          (∀ᶠ N in atTop,
            HasSum (logOrder L hL N) (gmt20MixedDerivative (shell ⟨D,L,hL,N⟩ g F j)) ∧
            ∀ n, ‖logOrder L hL N n‖ ≤ bound n) ∧
          (∀ n, Tendsto (fun N => logOrder L hL N n) atTop (𝓝 (periodOrder L n))) ∧
          Tendsto (fun N => gmt20MixedDerivative (shell ⟨D,L,hL,N⟩ g F j)) atTop
            (𝓝 (gmt20MixedDerivative (packet9MarkedCutoffFreeShell D g Zg J j L)))) ∧
        ∀ n, Tendsto (fun L => periodOrder L n) atTop
          (𝓝 (routeBMarkedTestedPlaneOrder D g anchor J j Y n))

/-- The producer's statement is the existence of a witness at every depth and arity. -/
theorem routeBPhysicalLogOrdersOn_iff
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (d : ℝ)
    (Z : (W.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ) :
    RouteBPhysicalLogOrdersOn P d Z ↔ ∀ i (g : ℝ), |g| < d → ∀ j m (hm : 0 < m),
      ∃ (V : ℝ → SelectedPlaneWords) (Y : SelectedPlaneWords),
        RouteBPhysicalWitnessAt (packet7C3SelectedChart P i) g (Z i g) j m hm V Y :=
  Iff.rfl

/-- Tested plane orders of two witnesses at the same depth coincide. -/
theorem routeB_physicalWitness_order_eq
    (D : AdaptedInfraredCutoffData) (g : ℝ) (Zg : ℕ → ℝ → ℂ) (j m : ℕ) (hm : 0 < m)
    (V V' : ℝ → SelectedPlaneWords) (Y Y' : SelectedPlaneWords)
    (h : RouteBPhysicalWitnessAt D g Zg j m hm V Y)
    (h' : RouteBPhysicalWitnessAt D g Zg j m hm V' Y')
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (band : ℝ)
    (hJ : Packet9FourierSupportedIn band J) (n : ℕ) :
    routeBMarkedTestedPlaneOrder D g ⟨m-1,Nat.sub_lt hm Nat.zero_lt_one⟩ J j Y n =
      routeBMarkedTestedPlaneOrder D g ⟨m-1,Nat.sub_lt hm Nat.zero_lt_one⟩ J j Y' n := by
  obtain ⟨_,_,_,_,_,hL,hP⟩ := h J band hJ
  obtain ⟨_,_,_,_,_,hL',hP'⟩ := h' J band hJ
  exact routeB_markedTestedPlaneOrder_eq_of_commonCutoffLimit D g _ J j n (Zg j) (Zg j) V V' Y Y'
    (hL.mono fun L hL hPos => (hL hPos).2.1 n) (hL'.mono fun L hL hPos => (hL hPos).2.1 n)
    (hP n) (hP' n)

/-- The producer's chosen witness has the tested plane orders of any other witness
at the same depth and arity. -/
theorem routeB_physicalProducer_order_eq_of_witness
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (d : ℝ)
    (Z : (W.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ)
    (hPhysical : RouteBPhysicalLogOrdersOn P d Z)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (hg : |g| < d)
    (j m : ℕ) (hm : 0 < m) (V' : ℝ → SelectedPlaneWords) (Y' : SelectedPlaneWords)
    (h' : RouteBPhysicalWitnessAt (packet7C3SelectedChart P i) g (Z i g) j m hm V' Y')
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (band : ℝ)
    (hJ : Packet9FourierSupportedIn band J) (n : ℕ) :
    routeBMarkedTestedPlaneOrder (packet7C3SelectedChart P i) g
        ⟨m-1,Nat.sub_lt hm Nat.zero_lt_one⟩ J j (hPhysical i g hg j m hm).choose_spec.choose n =
      routeBMarkedTestedPlaneOrder (packet7C3SelectedChart P i) g
        ⟨m-1,Nat.sub_lt hm Nat.zero_lt_one⟩ J j Y' n :=
  routeB_physicalWitness_order_eq (packet7C3SelectedChart P i) g (Z i g) j m hm
    (hPhysical i g hg j m hm).choose V' (hPhysical i g hg j m hm).choose_spec.choose Y'
    (hPhysical i g hg j m hm).choose_spec.choose_spec h' J band hJ n

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
