-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceOrdinarySeedRestore
public import TiltedIsing.Impl.RG.RouteBAllOrderSourceScale

import all TiltedIsing.Impl.RG.RouteBSourceEndpoints
import Mathlib.Tactic

/-! # The oriented, sampled Route B reference run at every source order -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- Keep the phase-zero UV sample at every source order. The field
normalization, source factorial and prescribed running contacts are
those of the original Taylor run. -/
@[expose] noncomputable def packet9RouteBReferenceAllOrderTaylorRun
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders)
    (hfin : ∀ f m hf χ α, (∑' r, (((g : ℂ) /
      (packet7C3Parameters (physicalNativeShellChart A)).discriminant)^r •
      V f m hf χ α r).variation univ) ≠ ⊤) :
    Item5PrescribedExpansion (physicalKernelChart A false) :=
  let G := physicalNativeShellChart A
  let W f m hf χ α := routeBReferenceUVMeasure G g V f m hf χ α (hfin f m hf χ α)
  routeBTaylorSeed
    { packet8RouteBReferencePhaseZeroRun A b g c V hfin with
      initial := fun e => sourceRGRawNormalize (1 + nativeStepRatio G g 0)
        (jetAntisymmetrize (routeBReferencePhaseZeroOrderedSource G b g c W e)) }

/-- Use the native sign of each running contact, reverse the UV field order
at each source occurrence, and include the normalized ordinary quartic
before the first shell. -/
@[expose] noncomputable def packet9RouteBReferenceAllOrderRun
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders)
    (hfin : ∀ f m hf χ α, (∑' r, (((g : ℂ) /
      (packet7C3Parameters (physicalNativeShellChart A)).discriminant)^r •
      V f m hf χ α r).variation univ) ≠ ⊤) :
    Item5PrescribedExpansion (physicalKernelChart A false) :=
  routeBRestoreInitialOrdinaryQuartic A g
    { packet9RouteBReferenceAllOrderTaylorRun A b g c V hfin with
      initial := (packet9RouteBReferenceAllOrderTaylorRun A b g (-c) V hfin).initial }

/-- The Taylor seed agrees with the order-two calibration on every source
word it used, including repeated source edges. -/
theorem packet9RouteBReferenceAllOrderTaylorRun_initial_eq
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (e : PosWord) (he : e.2.length ≤ 1) :
    (packet9RouteBReferenceAllOrderTaylorRun A b g c V hfin).initial e =
      (packet8RouteBReferencePhaseZeroTaylorRun A b g c V hfin).initial e := by
  funext n a x
  simp [packet9RouteBReferenceAllOrderTaylorRun, packet8RouteBReferencePhaseZeroTaylorRun,
    routeBTaylorSeed, packet8RouteBReferencePhaseZeroRun, routeBReferencePhaseZeroSource,
    routeBSourceEndpoint, sourceRGRawNormalize, he]

/-- Exterior projection and UV normalization give the initial source law
for the oriented run at every order. -/
theorem packet9RouteBReferenceAllOrderRun_initial_law
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) :
    SourceLaw (packet9RouteBReferenceAllOrderRun A b g c V hfin).initial := by
  let G := physicalNativeShellChart A
  let W f m hf χ α := routeBReferenceUVMeasure G g V f m hf χ α (hfin f m hf χ α)
  intro e n a x
  let U := routeBReferencePhaseZeroOrderedSource G b g (-c) W e
  let d : ℂ := ((e.1 :: e.2).length.factorial : ℂ)⁻¹
  let z : ℂ := (1 + nativeStepRatio G g 0)⁻¹ ^ (n / 2)
  change (∀ σ : Equiv.Perm (Fin n),
    d * (z * jetAntisymmetrize U n (a ∘ σ) (x ∘ σ)) =
      (Equiv.Perm.sign σ : ℂ) * (d * (z * jetAntisymmetrize U n a x))) ∧
    (¬ (2 ≤ n ∧ Even n ∧ InfraredBalancedLabels (fun i => (a i).1)) →
      d * (z * jetAntisymmetrize U n a x) = 0)
  refine ⟨fun σ => ?_, fun h => ?_⟩
  · rw [jetAntisymmetrize_permute]
    ring
  · have hz (π : Equiv.Perm (Fin n)) : U n (a ∘ π) (x ∘ π) = 0 := by
      have hp : ¬ (2 ≤ n ∧ Even n ∧ InfraredBalancedLabels (fun i => ((a ∘ π) i).1)) := by
        intro hh
        exact h ⟨hh.1, hh.2.1, (jetBalanced_comp a π).mp hh.2.2⟩
      simp only [U, routeBReferencePhaseZeroOrderedSource, dite_eq_right hp]
    simp only [jetAntisymmetrize, hz, mul_zero, Finset.sum_const_zero]

/-- UV orientation contributes one minus sign per source occurrence.
Reversing the singleton contact in the auxiliary run puts both
expansions under the same homogeneous transformation. -/
theorem packet9RouteBReferenceAllOrderRun_connectedOutput
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (j : ℕ) (e : SourceWord) (he : e ≠ []) :
    let Z := packet9RouteBReferenceAllOrderTaylorRun A b g c V hfin
    let Q := routeBRestoreInitialOrdinaryQuartic A g { Z with source := -Z.source }
    (packet9RouteBReferenceAllOrderRun A b g c V hfin).connectedOutput j e =
      fun n a x => (-1 : ℂ) ^ e.length * Q.connectedOutput j e n a x := by
  intro Z Q
  let G := physicalNativeShellChart A
  let W f m hf χ α := routeBReferenceUVMeasure G g V f m hf χ α (hfin f m hf χ α)
  have hInitial (w : PosWord) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
      (packet9RouteBReferenceAllOrderTaylorRun A b g (-c) V hfin).initial w n a x =
        (-1 : ℂ) ^ (w.2.length + 1) * Z.initial w n a x := by
    let d := (-1 : ℂ) ^ (w.2.length + 1)
    have ho (l : Fin n → JetLeg) (y : Fin n → Pt) :
        routeBReferencePhaseZeroOrderedSource G b g (-c) W w n l y =
          d * routeBReferencePhaseZeroOrderedSource G b g c W w n l y := by
      unfold routeBReferencePhaseZeroOrderedSource
      split_ifs <;> try exact (mul_zero _).symm
      simp only [Pi.neg_apply, neg_div, Finset.prod_neg, Finset.card_univ, Fintype.card_fin,
        List.length_cons, mul_assoc, ← Finset.mul_sum, d]
      ring
    change _ * (_ * jetAntisymmetrize (routeBReferencePhaseZeroOrderedSource G b g (-c) W w)
      n a x) = d * (_ * (_ * jetAntisymmetrize (routeBReferencePhaseZeroOrderedSource G b g c W w)
      n a x))
    simp only [jetAntisymmetrize, ho, mul_left_comm _ d, ← Finset.mul_sum]
  have hRun : packet9RouteBReferenceAllOrderRun A b g c V hfin = Q.routeBAllOrderScale (-1) := by
    let K := routeBRestoreInitialOrdinaryQuartic A g Z
    let update (I : PosWord → Raw) (S : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) :=
      { K with initial := I, source := S }
    apply congrArg₂ update
    · exact funext fun w => funext fun n => funext fun a => funext fun x => hInitial w n a x
    · funext t w u v
      change Z.source t w u v = (-1 : ℂ) * (-Z.source t w u v)
      ring
  rw [hRun, Q.routeBAllOrderScale_connectedOutput (-1) j e he]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
