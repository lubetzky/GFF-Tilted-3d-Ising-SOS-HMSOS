-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSelectedScalarTransportAssembly
import TiltedIsing.Impl.RG.SelectedReceivingTestedSum

/-! # The zero-exterior instance of the scalar order transport -/

public section

open MeasureTheory TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- Fixed-degree transport may permute the complete colour datum. Its
source owners and connected order are retained in the outer sum. -/
theorem routeB_scalarOrderTransport_of_groupedTransport
    (n : ℕ) (L B : SelectedP180ShapeHistory → ℂ) :
    let A := SourceRGVacuumColorDatum (n+1) × (Fin 2 → Fin (n+1))
    let key (o : SelectedP180ShapeHistory) :
        Σ r : ℕ, SourceRGVacuumColorDatum (r+1) × (Fin 2 → Fin (r+1)) :=
      ⟨o.1.r, packet9RouteBVacuumDatum o.1, fun l => (o.1.sourceSlots l).1⟩
    let read (F : SelectedP180ShapeHistory → ℂ) (a : A) :=
      ∑' o : {o // key o = ⟨n,a⟩}, F o.val
    Summable (fun o : {o : SelectedP180ShapeHistory // o.1.r = n} => L o.val) →
    Summable (read B) →
    (hRegroup : ∀ (d : Fin (n+1) → ℕ) (owner : Fin 2 → Fin (n+1)),
      (∑' a : {a : A // (a.1.degree,a.2) = (d,owner)}, read L a.val) =
        ∑' a : {a : A // (a.1.degree,a.2) = (d,owner)}, read B a.val) →
    (∑' o : {o : SelectedP180ShapeHistory // o.1.r = n}, L o.val) =
      ∑' a : A, read B a := by
  classical
  intro A key read hL hB hRegroup
  let X := {o : SelectedP180ShapeHistory // o.1.r = n}
  let keyAt (o : X) : A := cast (congrArg
    (fun r => SourceRGVacuumColorDatum (r+1) × (Fin 2 → Fin (r+1))) o.property) (key o.val).2
  have hKey (o : X) : key o.val = ⟨n,keyAt o⟩ := by
    rcases o with ⟨o, ho⟩
    change (key o).1 = n at ho
    cases ho
    rfl
  let E : (Σ a : A, {o // key o = ⟨n,a⟩}) ≃ X :=
    { toFun := fun ⟨_,o⟩ => ⟨o.val, congrArg Sigma.fst o.property⟩
      invFun := fun o => ⟨keyAt o, ⟨o.val, hKey o⟩⟩
      left_inv := by
        rintro ⟨a,o,ho⟩
        apply Sigma.subtype_ext
        · change keyAt ⟨o,congrArg Sigma.fst ho⟩ = a
          exact sigma_mk_injective (i := n) ((hKey ⟨o,congrArg Sigma.fst ho⟩).symm.trans ho)
        · rfl
      right_inv := fun _ => rfl }
  have hSigma : Summable (fun x => L (E x).val) := E.summable_iff.mpr hL
  have hLeft : (∑' o : X, L o.val) = ∑' a : A, read L a := by
    rw [← E.tsum_eq (fun o => L o.val)]
    exact hSigma.tsum_sigma' fun a => hSigma.sigma_factor a
  have hReadL : Summable (read L) := hSigma.sigma
  let group (a : A) := (a.1.degree,a.2)
  have hGroup (F : A → ℂ) (hF : Summable F) :
      (∑' a, F a) = ∑' d, ∑' a : {a // group a = d}, F a.val := by
    exact (hF.hasSum.tsum_fiberwise group).tsum_eq.symm
  rw [hLeft, hGroup _ hReadL, hGroup _ hB]
  exact tsum_congr fun d => hRegroup d.1 d.2

/-- The selected scalar Fourier receiver follows from the finite comparison
at each connected order, child degree vector and ordered source allocation. -/
theorem routeB_selectedScalarOccurrenceFourier_of_groupedTransport
    (D : AdaptedInfraredCutoffData) (g κ r : ℝ) (c : Fin 3 → Bool → ℂ) (U : State)
    {K : KernelChart} (Q : Item5PrescribedExpansion K) (hκ : 0 ≤ κ)
    (B : ℕ → SelectedPlaneWords) :
    let R j := receiverWords D g c j (U j)
    let row j col V o := selectedP180PlaneOccurrenceTerm D g j V col (.inr 1) o
    let key (o : SelectedP180ShapeHistory) :
        Σ n : ℕ, SourceRGVacuumColorDatum (n+1) × (Fin 2 → Fin (n+1)) :=
      ⟨o.1.r, packet9RouteBVacuumDatum o.1, fun l => (o.1.sourceSlots l).1⟩
    let test (q : ReferenceSamplingPlane) (j : ℕ) (col : Colour) (V : SelectedPlaneWords)
        (o : SelectedP180ShapeHistory) :=
      ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 * ∫ᵛ x, packet8ForwardPhase q (displacement D x)
        ∂[ContinuousLinearMap.mul ℝ ℂ; row j col V o]
    absoluteRowsTaylorLocalized D g κ R →
    (∀ j col E, MeasurableSet E →
      HasSum (fun o => row j col (R j) o E) (U j 0 2 Fin.elim0 col E)) →
    (∀ j (i t : Fin 3), Summable (fun y : Pt × BulkVacuumRowIndex 2 =>
      ‖bulkVacuumBBFRow (Q.toPrimitive.paired j) (Q.toPrimitive.sourcePrepared j)
        [(0,i),(-y.1,t)] y.2‖)) →
    (∀ j i t (p : ReferenceSamplingPlane), p ∈ Metric.ball 0 r →
      let k := packet8Refl p
      let q : ReferenceSamplingPlane := WithLp.toLp 2 ![k.1,k.2]
      let e (z : Pt) : SourceWord := [(0,i),(-z,t)]
      ∀ n (d : SourceRGVacuumColorDatum (n+1)) (owner : Fin 2 → Fin (n+1)),
        (∑' o : {o // key o = ⟨n,d,owner⟩}, test q j ![i,t] (B j) o.val) =
          ∑' z, heightTestPhase (packet8ReflInv k) (-z) * 2 *
            ((((n+1).factorial : ℂ)⁻¹ * ((e z).length.factorial : ℂ)⁻¹ *
              ∏ l, (((subword (e z) owner l).length.factorial : ℕ) : ℂ)) *
              sourceRGVacuumContraction (Q.toPrimitive.paired j) (n+1) d
                (fun l => Q.toPrimitive.sourcePrepared j (subword (e z) owner l)))) →
    (hRegroup : ∀ j i t (p : ReferenceSamplingPlane), p ∈ Metric.ball 0 r →
      let k := packet8Refl p
      let q : ReferenceSamplingPlane := WithLp.toLp 2 ![k.1,k.2]
      ∀ n (d : Fin (n+1) → ℕ) (owner : Fin 2 → Fin (n+1)),
        let A := {a : SourceRGVacuumColorDatum (n+1) × (Fin 2 → Fin (n+1)) //
          (a.1.degree,a.2) = (d,owner)}
        (∑' a : A, ∑' o : {o // key o = ⟨n,a.val⟩}, test q j ![i,t] (R j) o.val) =
          ∑' a : A, ∑' o : {o // key o = ⟨n,a.val⟩}, test q j ![i,t] (B j) o.val) →
    RouteBSelectedScalarOccurrenceFourier D g r c U Q := by
  intro R row key test hRows hScalar hMass hPrepared hRegroup
  refine routeB_selectedScalarOccurrenceFourier_of_preparedAllocations_and_orderTransport
    D g κ r c U Q hκ B hRows hScalar hMass hPrepared ?_
  intro j i t p hp k q n
  refine routeB_scalarOrderTransport_of_groupedTransport n (test q j ![i,t] (R j))
    (test q j ![i,t] (B j)) ?_ ?_ (hRegroup j i t p hp n)
  · let : Countable SelectedP180ShapeHistory := selectedP180ShapeHistory_countable
    let F (x : Pos 0 2) := packet8ForwardPhase q (displacement D x)
    have hF : Measurable F :=
      (continuous_forwardPhase q).measurable.comp (measurable_displacement D)
    have hs := receivingWord_hasSum_integral_of_setwise (row j ![i,t] (R j))
      (U j 0 2 Fin.elim0 ![i,t])
      (routeB_localizedScalarVariation_of_absoluteRows D g κ R hκ hRows j ![i,t])
      (hScalar j ![i,t]) F hF (fun x => (norm_forwardPhase q (displacement D x)).le)
    exact (hs.mul_left _).summable.comp_injective Subtype.val_injective
  · have hs := (routeB_item5OrderFourier_hasSum_allocations_of_summable Q j i t k n
      (hMass j i t)).summable
    exact hs.congr fun a => (hPrepared j i t p hp n a.1 a.2).symm

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
