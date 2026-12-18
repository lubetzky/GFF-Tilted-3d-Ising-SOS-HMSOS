-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InitialBilinearOccurrenceProduction
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SingletonRemainderHasSum

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BilinearProbeLimit
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5LocalSource
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialHistory
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ObservationLimits

/-! # Production of the signed singleton field series at every shell -/

public section

open Filter Topology
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

private theorem tendsto_singletonField_of_degree_lt_two
    (B : Item5PrimitivePrefix D) (j : ℕ) (e : CoefficientRgEdge) {n : ℕ} (hn : n < 2)
    (l : Fin n → JetLeg) (x : Fin n → Pt)
    (hprepared : Tendsto
      (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).prepared (j := j)
        (fun i : Fin (j + 1) => B.history i.val) (B.source j) [e] n l x)
      Item5Cutoff.exhaustion (𝓝 (B.sourcePrepared j [e] n l x))) :
    Tendsto
      (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).field (j := j)
        (fun i : Fin (j + 1) => B.history i.val) (B.source j) (F.1.lattice j) (B.paired j) [e] n l x)
      Item5Cutoff.exhaustion
      (𝓝 (orderedField (B.paired j) (B.sourcePrepared j) [e] n l x)) := by
  let H : Hist j := fun i => B.history i.val
  let carry (F : Item5Cutoff) := (B.centeredPrefix F.1 j).prepared (j := j) H (B.source j) [e] n l x
  let field (F : Item5Cutoff) := (B.centeredPrefix F.1 j).field (j := j) H (B.source j)
    (F.1.lattice j) (B.paired j) [e] n l x
  have hEq (F : Item5Cutoff) : carry F = field F :=
    (Item5Observation.centeredField_eq_prepared_of_degree_lt_two
      (B.centeredPrefix F.1 j) (j := j) H (B.source j) (F.1.lattice j) (B.paired j) [e] (n := n)
      hn l x).symm
  have hlim := @Filter.Tendsto.congr _ _ carry field _ _ hEq hprepared
  let result := orderedField (B.paired j) (B.sourcePrepared j) [e] n l x
  have hresult : result = B.sourcePrepared j [e] n l x :=
    Item5Observation.orderedField_eq_prepared_of_degree_lt_two
      (B.paired j) (B.sourcePrepared j) [e] (n := n) hn l x
  change Tendsto field Item5Cutoff.exhaustion (𝓝 result)
  rw [hresult]
  exact hlim

/-- The moving singleton field coefficients follow from the ordinary
and singleton remainder limits, the predecessor envelope at source
order one, and the current complete Wick envelope. For degrees below
two there is only the prepared carry. -/
theorem tendsto_singletonField_of_predecessorEnvelopes
    (B : Item5PrimitivePrefix D) (hValid : ∀ k, D.sampler.Valid D.shell (k + 1))
    (j : ℕ) (e : CoefficientRgEdge)
    {κ b τ c₁ cΓ R : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (hτ : 0 ≤ τ)
    {C₀ cap : ENNReal} (hC₀ : C₀ < ⊤) (hcap : cap < ⊤)
    (hS : D.loc = .sine → j ≠ 0 →
      Nonempty (SineBranchShellControl (B.paired j) κ (infraredScale D.shell j) c₁ cΓ R))
    (ho : ∀ n a x, Tendsto (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).ordinary.value n a x)
      Item5Cutoff.exhaustion (𝓝 ((B.ordinaryRemainder j).value n a x)))
    (hs : ∀ f n a x, Tendsto (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).source f n a x)
      Item5Cutoff.exhaustion (𝓝 (B.sourcePrefix j f n a x)))
    (hO : wickJoinedNormAt (B.ordinaryRemainder j) κ b (infraredScale D.shell j) < ⊤)
    (hE : ∀ F : Item5Cutoff, Env (item5RelativeOccurrenceRow (B.addressRemainder j)
      (D.item5PositiveAddressTransport.remainder B j 0) F
      (Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)) κ b
      (infraredScale D.shell j) (infraredScale D.shell j)) C₀)
    (hrows : ∀ F : Item5Cutoff, Env (item5RelativeOccurrenceRow
      (fun p => B.addressFieldRows j p (B.addressRemainder j))
      (B.fieldRowsTransport j 0) F
      (Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)) κ b
      (infraredScale D.shell j) (infraredScale D.shell (j + 1))) cap) :
    ∀ n l x, Tendsto
      (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).field (j := j)
        (fun i => B.history i.val) (B.source j) (F.1.lattice j) (B.paired j) [e] n l x)
      Item5Cutoff.exhaustion
      (𝓝 (orderedField (B.paired j) (B.sourcePrepared j) [e] n l x)) := by
  let f : PosWord := (e, [])
  let budget : ℕ → ENNReal := fun _ => C₀
  have hbudget (m : ℕ) (_ : m < (f.1 :: f.2).length) : budget m < ⊤ := hC₀
  have hpred (m : ℕ) (hm : m < (f.1 :: f.2).length) (F : Item5Cutoff) :
      Env (item5RelativeOccurrenceRow (B.addressRemainder j)
        (D.item5PositiveAddressTransport.remainder B j m) F
        (Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)) κ b
        (infraredScale D.shell j) (infraredScale D.shell j)) (budget m) := by
    have hm' : m < 1 := hm
    have hm₀ : m = 0 := Nat.lt_one_iff.mp hm'
    subst m
    exact hE F
  intro n
  cases n with
  | zero =>
    intro l x
    exact tendsto_singletonField_of_degree_lt_two B j e (Nat.zero_lt_succ 1) l x
      (B.tendsto_preparedInput_of_remainderLimits j ho hs [e] 0 l x)
  | succ n =>
    cases n with
    | zero =>
      intro l x
      exact tendsto_singletonField_of_degree_lt_two B j e (Nat.lt_succ_self 1) l x
        (B.tendsto_preparedInput_of_remainderLimits j ho hs [e] 1 l x)
    | succ k =>
      intro l x
      exact (B.tendsto_field_and_hasSum_of_occurrenceEnvelopes hValid j f (n := k) l x hκ hb hτ
        hS ho hs hO budget hbudget hpred hcap hrows).1

/-- The earlier remainder envelope and the current Wick occurrence
envelope give the moving field limit needed by the zero-momentum probe.
At shell zero the endpoint controls the carry. At positive shells the
carry is supported at the source anchor. -/
theorem tendsto_bilinearObservation_of_predecessorEnvelopes
    (B : Item5PrimitivePrefix D) (hValid : ∀ k, D.sampler.Valid D.shell (k + 1))
    (j : ℕ) (hz : (B.history 0).2 = 0) (e : CoefficientRgEdge) (v w : Fin 2)
    {κ b ρ τ c₁ cΓ R : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (hρ : 0 < ρ) (hτ : 0 ≤ τ)
    {C C₀ cap : ENNReal} (hC : C < ⊤) (hC₀ : C₀ < ⊤) (hcap : cap < ⊤)
    (hstart : j = 0 → SourceTranslation D.p B.initial ∧
      item5EndpointMass (Item5Expansion.positiveWords B.initial) κ b
        (infraredScale D.shell 0) ρ ≤ C)
    (hS : D.loc = .sine → j ≠ 0 →
      Nonempty (SineBranchShellControl (B.paired j) κ (infraredScale D.shell j) c₁ cΓ R))
    (ho : ∀ n a x, Tendsto (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).ordinary.value n a x)
      Item5Cutoff.exhaustion (𝓝 ((B.ordinaryRemainder j).value n a x)))
    (hs : ∀ f n a x, Tendsto (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).source f n a x)
      Item5Cutoff.exhaustion (𝓝 (B.sourcePrefix j f n a x)))
    (hO : wickJoinedNormAt (B.ordinaryRemainder j) κ b (infraredScale D.shell j) < ⊤)
    (hE : ∀ F : Item5Cutoff, Env (item5RelativeOccurrenceRow (B.addressRemainder j)
      (D.item5PositiveAddressTransport.remainder B j 0) F
      (Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)) κ b
      (infraredScale D.shell j) (infraredScale D.shell j)) C₀)
    (hrows : ∀ F : Item5Cutoff, Env (item5RelativeOccurrenceRow
      (fun p => B.addressFieldRows j p (B.addressRemainder j))
      (B.fieldRowsTransport j 0) F
      (Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)) κ b
      (infraredScale D.shell j) (infraredScale D.shell (j + 1))) cap) :
    let o := Item5Observation.bilinear e v w
    Tendsto (fun F : Item5Cutoff => Item5Observation.finite B F.1 F.2 j o)
      Item5Cutoff.exhaustion (𝓝 (Item5Observation.production B j o)) := by
  let l : Fin 2 → JetLeg :=
    fun i => ((![jetBlackLabel v, jetWhiteLabel w] : Fin 2 → Fin 4) i, JetMultiIndex.zero)
  have hcoeff := B.tendsto_singletonField_of_predecessorEnvelopes hValid j e hκ hb hτ
    hC₀ hcap hS ho hs hO hE hrows 2 l
  cases j with
  | zero =>
    obtain ⟨htrans, hmass⟩ := hstart rfl
    exact B.tendsto_bilinearObservation_zero_of_endpointMass_and_occurrenceEnvelope
      hz htrans hValid e v w hκ hb hρ hτ hC hcap hmass hrows hcoeff
  | succ j =>
    have ht : 0 < infraredScale D.shell (j + 1 + 1) :=
      div_pos D.shell.dStar.property (by positivity)
    exact B.tendsto_bilinearObservation_succ_of_fieldLimit_and_occurrenceEnvelopes j hz hValid
      e v w κ b (infraredScale D.shell (j + 1)) (infraredScale D.shell (j + 1 + 1))
      hκ hb ht hτ hcap hrows hcoeff

/-- The carry of the actual unit insertion is summable at the observed
edge, including a unit born in the initial endpoint. The fixed-edge
insertion only needs its on-site support for this read. -/
theorem summable_bilinearCarry_withUnitSource
    (B : Item5PrimitivePrefix D) (hz : (B.history 0).2 = 0) (j k : ℕ)
    (e : CoefficientRgEdge) (v w : Fin 2) (a : Fin 2 → Fin 4) :
    Summable (fun x => bilinear e ((B.withUnitSource k e v w).sourcePrepared j [e]) a
      (fun _ => JetMultiIndex.zero) x) := by
  let U := B.withUnitSource k e v w
  cases j with
  | succ j => exact U.summable_bilinearCarry_succ j e a
  | zero =>
    have hU : (U.history 0).2 = 0 := hz
    have hprepare : U.sourcePrepared 0 [e] = U.initial (e, []) :=
      U.sourcePrepared_zero_eq_endpoint hU [e]
    rw [hprepare]
    let coeff (f : Fin 2) (g : Fin 2) : ℂ := if e = e ∧ f = v ∧ g = w then 1 else 0
    have hlocal : U.initial (e, []) =
        if k = 0 then sourceLocal e coeff else fun _ _ _ => 0 := by
      simp only [U, withUnitSource, and_true, coeff]
    rw [hlocal]
    by_cases h : k = 0
    · rw [ite_eq_left h]
      let f (x : Fin 2 → Pt) := bilinear e (sourceLocal e coeff) a (fun _ => JetMultiIndex.zero) x
      refine ((hasSum_ite_eq (0 : Fin 2 → Pt) (f 0)).congr_fun fun x => ?_).summable
      by_cases hx : x = 0
      · subst x
        exact (ite_eq_left rfl).symm
      · rw [ite_eq_right hx]
        change sourceLocal e coeff 2 (fun i => (a i, JetMultiIndex.zero)) (fun i => x i + anchor e) = 0
        apply item5_sourceLocal_eq_zero_of_unsupported
        intro h
        apply hx
        funext i
        exact add_right_cancel ((congrFun h.2 i).trans (zero_add (anchor e)).symm)
    · rw [ite_eq_right h]
      exact summable_zero

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

namespace TiltedIsing.Impl.RG.Packet3.Item5Observation

/-- The signed chronological series of the generated local bilinear
sums to the production difference, using the same predecessor and
field envelopes that control its moving singleton probe. -/
theorem hasSum_bilinear_of_predecessorEnvelopes
    {D : KernelChart} (X Y : Item5PrimitivePrefix D)
    (hValid : ∀ k, D.sampler.Valid D.shell (k + 1))
    (j : ℕ) (e : CoefficientRgEdge) (v w : Fin 2)
    {κ b ρ τ c₁ cΓ R : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (hρ : 0 < ρ) (hτ : 0 ≤ τ)
    {C C₀ cap markCap : ENNReal} (hC : C < ⊤) (hC₀ : C₀ < ⊤)
    (hcap : cap < ⊤) (hmark : markCap < ⊤) :
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let weight := Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)
    (∀ F : Item5Cutoff, jointSectorMass (finiteMassKernel X Y F.1 F.2 hValid j 2)
      κ b t 2 0 ≤ markCap) →
    (∀ B ∈ ({X, Y} : Set (Item5PrimitivePrefix D)),
      (B.history 0).2 = 0 ∧
      (j = 0 → SourceTranslation D.p B.initial ∧
        item5EndpointMass (Item5Expansion.positiveWords B.initial) κ b
          (infraredScale D.shell 0) ρ ≤ C) ∧
      (D.loc = .sine → j ≠ 0 → Nonempty (SineBranchShellControl (B.paired j) κ s c₁ cΓ R)) ∧
      (∀ n a x, Tendsto (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).ordinary.value n a x)
        Item5Cutoff.exhaustion (𝓝 ((B.ordinaryRemainder j).value n a x))) ∧
      (∀ f n a x, Tendsto (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).source f n a x)
        Item5Cutoff.exhaustion (𝓝 (B.sourcePrefix j f n a x))) ∧
      wickJoinedNormAt (B.ordinaryRemainder j) κ b s < ⊤ ∧
      (∀ F : Item5Cutoff, Env (item5RelativeOccurrenceRow (B.addressRemainder j)
        (D.item5PositiveAddressTransport.remainder B j 0) F weight κ b s s) C₀) ∧
      (∀ F : Item5Cutoff, Env (item5RelativeOccurrenceRow
        (fun p => B.addressFieldRows j p (B.addressRemainder j))
        (B.fieldRowsTransport j 0) F weight κ b s t) cap)) →
    let o := Item5Observation.bilinear e v w
    let A := addressChronological X Y j o
    HasSum (fun i : A.Supported => A.coefficient i.val) (production Y j o - production X j o) := by
  intro s t weight hmarked hside o A
  have hlim (B : Item5PrimitivePrefix D) (hB : B ∈ ({X, Y} : Set (Item5PrimitivePrefix D))) :
      Tendsto (fun F : Item5Cutoff => finite B F.1 F.2 j o) Item5Cutoff.exhaustion
        (𝓝 (production B j o)) := by
    obtain ⟨hz, hstart, hS, ho, hs, hO, hE, hrows⟩ := hside B hB
    exact B.tendsto_bilinearObservation_of_predecessorEnvelopes hValid j hz e v w
      hκ hb hρ hτ hC hC₀ hcap hstart hS ho hs hO hE hrows
  exact hasSum_bilinear_of_finiteMass_and_sideLimits X Y hValid j e v w κ b hb hmark hmarked
    (hlim X (Set.mem_insert _ _)) (hlim Y (Set.mem_insert_of_mem _ rfl))

/-- The singleton field limits pass through the actual moving sampler
trim. The finite marked sector cap then gives the signed chronological
production sum at each remainder coefficient. -/
theorem hasSum_singletonRemainder_of_predecessorEnvelopes
    {D : KernelChart} (X Y : Item5PrimitivePrefix D)
    (hValid : ∀ k, D.sampler.Valid D.shell (k + 1))
    (j : ℕ) (e : CoefficientRgEdge) (n : ℕ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    {κ b τ c₁ cΓ R : ℝ} (hκ : 0 < κ) (hb : 0 < b) (hτ : 0 ≤ τ)
    {C₀ rowCap fieldCap markCap : ENNReal} (hC₀ : C₀ < ⊤)
    (hrow : rowCap < ⊤) (hfield : fieldCap < ⊤) (hmark : markCap < ⊤) :
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let weight := Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)
    (∀ F : Item5Cutoff, (∑' k, jointSectorMass
      (finiteMassKernel X Y F.1 F.2 hValid j 1) κ b t k 0) ≤ markCap) →
    (∀ B ∈ ({X, Y} : Set (Item5PrimitivePrefix D)),
      (D.loc = .sine → j ≠ 0 → Nonempty (SineBranchShellControl (B.paired j) κ s c₁ cΓ R)) ∧
      (∀ n a x, Tendsto (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).ordinary.value n a x)
        Item5Cutoff.exhaustion (𝓝 ((B.ordinaryRemainder j).value n a x))) ∧
      (∀ f n a x, Tendsto (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).source f n a x)
        Item5Cutoff.exhaustion (𝓝 (B.sourcePrefix j f n a x))) ∧
      wickJoinedNormAt (B.ordinaryRemainder j) κ b s < ⊤ ∧
      (∀ F : Item5Cutoff, Env (item5RelativeOccurrenceRow (B.addressRemainder j)
        (D.item5PositiveAddressTransport.remainder B j 0) F weight κ b s s) C₀) ∧
      (∀ F : Item5Cutoff, Env (item5RelativeOccurrenceRow
        (fun p => B.addressFieldRows j p (B.addressRemainder j))
        (B.fieldRowsTransport j 0) F weight κ b s t) rowCap) ∧
      (∀ F : Item5Cutoff,
        let A (p : Item5RemainderSlot) := B.addressField j p (B.addressRemainder j)
        let T : Item5RelativeOccurrenceTransport A := fun _ u r =>
          (B.translateField j u (B.translateRemainder u j) (r.atAnchor 0)).trans
            (Equiv.cast (congrArg (fun p => (A p).Ix) (r.atAnchor_eq_translate_zero u).symm))
        Env (item5RelativeOccurrenceRow A (T 0) F weight κ b s t) fieldCap)) →
    let o := Item5Observation.remainder (e, []) n l x
    let A := addressChronological X Y j o
    HasSum (fun i : A.Supported => A.coefficient i.val) (production Y j o - production X j o) := by
  intro s t weight hmarked hside o A
  have hts : t ≤ s := by
    change infraredScale D.shell (j + 1) ≤ infraredScale D.shell j
    rw [infraredScale_succ]
    have hs : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
    linarith
  refine hasSum_singletonRemainder_of_fieldLimits_and_occurrenceEnvelopes
    X Y hValid j e n l x κ b s hκ hb hts hτ hmark hmarked ?_
  intro B hB
  obtain ⟨hS, ho, hs, hO, hE, hrows, hfull⟩ := hside B hB
  exact ⟨⟨fieldCap, hfield, hfull⟩,
    B.tendsto_singletonField_of_predecessorEnvelopes hValid j e hκ.le hb hτ
      hC₀ hrow hS ho hs hO hE hrows⟩

end TiltedIsing.Impl.RG.Packet3.Item5Observation
