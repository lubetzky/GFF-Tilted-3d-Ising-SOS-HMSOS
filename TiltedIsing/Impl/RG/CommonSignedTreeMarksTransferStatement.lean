-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorHeightNativeMember
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectedBulkTail
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusRepeatedRoots
public import TiltedIsing.Impl.RG.CriticalFlowFixedDispersion
public import TiltedIsing.Impl.RG.CriticalFlowProposition10
public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceKernel
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesFermiSupport
public import TiltedIsing.Impl.RG.BulkFirstStepSourceMarkedSupport

@[expose] public section
namespace TiltedIsing.Impl.RG.P188
open Lozenge Packet3 Weak51 Filter
open scoped Classical ENNReal NNReal BigOperators
noncomputable section
abbrev Pos := {v : ℝ // 0 < v}
variable {F : Weak51.Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
  {hx : (x,y) ∈ F.K} {w : LiquidHoneycombWeights}
local instance p188FieldOccurrenceOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))
variable (T : Packet8NativeTrajectoryAt hb hx w d)

/-- Carries the all-radius estimate and signed expansion to the matched
parameter. Theorem 5.13 [`thm:bulk-first-step`]; Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]. -/
def Seed (B : ℝ) (R : ℝ≥0) : Prop :=
  (∀ ρ : ℝ≥0, ρ ≤ R → firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight ρ ≤
    ENNReal.ofReal (d + B * ρ)) ∧ ∀ J, MovingFirstStepSignedSourceExpansion T.split
      (T.packetOne.K T.weight) T.packetOne.packingSize (T.packetOne.packing T.weight)
      T.sites T.parameter R J

/-- Compensated zero word and ordered positive words. §5.4.1 [`sec:infrared-scales`]; Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.30 [`lem:source-endpoints-localization`]. -/
def input : SourceWord → Raw
  | [] => T.outerInput.value
  | e :: es => firstStepOrderedSourceEndpoint T.bulk T.outer.shell.p (e, es)
def pairing := sourceRGShellPairing T.outer (movingNativeCorrectionSymbol T.outer)
def counts {m : ℕ} (e : Fin m → CoefficientRgEdge) : FirstBulkSourceMultiIndex :=
  (↑(List.ofFn e) : Multiset CoefficientRgEdge).toFinsupp

/-- Each ordering receives μ!/m! of the outer monomial coefficient, plus its
connected correction. Basing removes the empty word. Theorem 5.13 [`thm:bulk-first-step`]; the proof of Lemma 5.30 [`lem:source-endpoints-localization`]. -/
def uv {m : ℕ} (e : Fin m → CoefficientRgEdge) : ℂ :=
  if m = 0 then 0 else
    T.bulk ∅ (counts e) * ((∏ b ∈ (counts e).support, (((counts e) b).factorial : ℂ)) /
      (m.factorial : ℂ)) + connectedScalar (pairing T) (input T) (List.ofFn e)

/-- One root for the whole sum. Reflect field positions into the coordinates of
the physical edge endpoints. Theorem 5.13 [`thm:bulk-first-step`]; §5.4.1 [`sec:infrared-scales`]. -/
def mass (a c : Pos) (ρ : ℝ≥0) : ℝ≥0∞ :=
  ⨆ root : FieldOccurrence, ∑' (n : ℕ) (m : ℕ)
      (z : Fin n → JetLeg × Pt) (e : Fin m → CoefficientRgEdge),
    let S := firstBulkSourceMarkedSupport (Finset.univ.image
      (initialEndpoint_originalTuple (fun i => (z i).1.1) (fun i => -(z i).2))) (counts e)
    let v := if n = 0 then uv T e else
      T.correctedSource (List.ofFn e) n (fun i => (z i).1) (fun i => (z i).2)
    if root ∈ S then ENNReal.ofReal (‖v‖ * c.val^n / n.factorial * (ρ : ℝ)^m *
      Real.exp (a.val * anchoredTreeLength S)) else 0

def AbsSum {ι : Type*} (f : ι → ℂ) (z : ℂ) := Summable (fun i => ‖f i‖) ∧ HasSum f z

/-- Symmetric positive-order coefficients reconstruct the named function by an
absolute sum of individual labelled monomials. Theorem 5.13 [`thm:bulk-first-step`]; the proof of Theorem 5.13 [`thm:bulk-first-step`]; §5.5.1 [`sec:bulk-sources`]. -/
def Taylor (r : ℝ≥0) (W : (m : ℕ) → (Fin (m+1) → CoefficientRgEdge) → ℂ)
    (G : ∀ E : Finset CoefficientRgEdge, CoefficientRgFiniteSource E → ℂ) : Prop :=
  (∀ m e (σ : Equiv.Perm (Fin (m+1))), W m (e ∘ σ) = W m e) ∧
  ∀ E (A : CoefficientRgFiniteSource E), ‖A‖ < (r : ℝ) →
    AbsSum (fun v : Σ m : ℕ, Fin (m+1) → E =>
      W v.1 (fun i => (v.2 i).val) * ∏ i, A (v.2 i)) (G E A)

/-- The joint bound includes radius zero (Theorem 5.13 [`thm:bulk-first-step`]).
The field and vacuum root sums certify the fixed-scale integration
(Theorem 5.13 [`thm:bulk-first-step`]; the proof of Theorem 5.13 [`thm:bulk-first-step`]; §5.4.1 [`sec:infrared-scales`]). Both based series
reconstruct their physical outputs (Theorem 5.13 [`thm:bulk-first-step`]; §5.5.1 [`sec:bulk-sources`]). -/
def Corrected (a c K : Pos) (r : ℝ≥0) : Prop :=
  (∀ ρ : ℝ≥0, ρ ≤ r → mass T a c ρ ≤ ENNReal.ofReal (K.val * (d + ρ))) ∧
  (∀ l n α p, 0 < n → AbsSum (fun i => orderedFieldRoot (pairing T) (input T) l i n α p)
    (T.correctedSource l n α p)) ∧
  (∀ l : SourceWord, l ≠ [] → AbsSum (connectedScalarRoot (pairing T) (input T) l)
    (connectedScalar (pairing T) (input T) l)) ∧
  (∀ n α p, Taylor r (fun _ e => T.correctedSource (List.ofFn e) n α p)
    (fun _ A => T.sourceField A n α p)) ∧ Taylor r (fun _ e => uv T e) (fun _ A => T.uvSource A)

/-- The fixed packet and the temperature-indexed choices.
Lemma 5.27 [`lem:moving-first-integration`]; Theorem 5.29 [`thm:matched-bulk-flow`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]. -/
structure Selection (F : Weak51.Family) (W : CoefficientRgCompactLiquidWeightSet) (support : Pos) where
  ε : ConditionalRGDegreeParameter
  s : Pos
  b : ℝ
  P : VacuumPacketOneMember W support.val s b
  a : Pos
  B : Pos
  q : Pos
  start : ℝ
  cold : ∀ β : ℝ, start ≤ β → β ∈ (F.D.slice β).betaRange
  pick : ∀ β (h : start ≤ β) (t : F.K) (i : W.weights) (sites : ℕ ≃ HexCoord),
    let Q := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β (cold β h)
      t.val (coefficientRgSlopeMemSlice F.range t.property β))
    {u : DressedSourceParameter s.val b // firstBulkSourceMarkedNorm
      (movingFirstStepBulkKernel Q (P.K i) P.packingSize (P.packing i) sites u) a
      ⟨16/ε.val, div_pos (by norm_num) ε.property.1⟩ 0 ≤
        ENNReal.ofReal (coefficientRgMovingScale B.val q.val β)} × SourceCriticalCoordinates

variable {W : CoefficientRgCompactLiquidWeightSet} {support : Pos} (S : Selection F W support)
def run (β : ℝ) (h : S.start ≤ β) (t : F.K) (i : W.weights) (sites : ℕ ≃ HexCoord) :
    Packet8NativeTrajectoryAt (S.cold β h) (x := t.val.1) (y := t.val.2) t.property i.val
      (coefficientRgMovingScale S.B.val S.q.val β) :=
  let v := S.pick β h t i sites
  ⟨W, support.val, S.s, S.b, S.P, i, rfl, sites, S.a, S.ε, v.1.val, v.1.property, v.2⟩

def Along (p : ∀ {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x,y) ∈ F.K}
    {w : LiquidHoneycombWeights} (d : ℝ), Packet8NativeTrajectoryAt hb hx w d → Prop) : Prop :=
  ∀ᶠ β : ℝ in atTop, ∀ (h : S.start ≤ β) (t : F.K) (i : W.weights) (sites : ℕ ≃ HexCoord),
    p _ (run S β h t i sites)

/-- Matching, original action and cold sizes (Theorem 5.29 [`thm:matched-bulk-flow`]), with the outer
source witness on that member (Lemma 5.27 [`lem:moving-first-integration`]; Lemma 5.30 [`lem:source-endpoints-localization`]). -/
def Packet4 (κ : Pos) (R : ℝ≥0) : Prop :=
  (∀ i u, CriticalFlowFixedDispersionStatement (physicalNativeShellChart
    (movingNativeChart (S.P.O i u))) κ) ∧ ∃ M A X L : Pos, Along S fun d T =>
    T.IsMatched ∧ physicalChartParameterNorm T.parameter.val ≤ M.val*d ∧
    |T.initialReadout.quartic.re| ≤ A.val*d ∧ ‖T.coordinates.2.2‖ ≤ X.val*d ∧
    |T.quarticLimit| ≤ L.val*d ∧ Seed T S.B.val R

/-- The reduced spatial weight, bound and radius precede temperature and finite
support on this selection. Theorem 5.13 [`thm:bulk-first-step`]; §5.4.1 [`sec:infrared-scales`]; Lemma 5.30 [`lem:source-endpoints-localization`]. -/
def Packet3Estimate (c : Pos) (R : ℝ≥0) : Prop :=
  ∃ (a K : Pos) (r : ℝ≥0), a.val < S.a.val ∧ 0 < r ∧ r ≤ R ∧
    Along S fun _ T => Corrected T a c K r

/-- Under the existing inputs. Prescribe the degree weight and select
an admissible scale below the cap. Theorem 5.13 [`thm:bulk-first-step`]; §5.4.1 [`sec:infrared-scales`]; Lemma 5.27 [`lem:moving-first-integration`]. -/
def Statement (F : Weak51.Family) (W : CoefficientRgCompactLiquidWeightSet) (c : Pos) : Prop :=
  ∃ support κ : Pos, ∀ cap : Pos, ∃ (S : Selection F W support) (R : ℝ≥0),
    S.s.val ≤ cap.val ∧ 0 < R ∧ R ≤ 1 ∧ Packet4 S κ R ∧ Packet3Estimate S c R

/-- Both readouts use the parameter and matching coordinates of the same pick. -/
theorem run_pick (β : ℝ) (h : S.start ≤ β) (t : F.K) (i : W.weights) (sites : ℕ ≃ HexCoord) :
    (run S β h t i sites).parameter.val = (S.pick β h t i sites).1.val.val ∧
      (run S β h t i sites).coordinates = (S.pick β h t i sites).2 :=
  ⟨rfl, rfl⟩

/-- The ordered correction consumes the compensated ordinary word. -/
theorem input_nil : input T [] = T.outerInput.value := rfl

/-- The field function in the consumer evaluates the positive corrected rows. -/
theorem sourceField_reduction {E : Finset CoefficientRgEdge}
    (A : CoefficientRgFiniteSource E) (n : ℕ) (α : Fin n → JetLeg) (p : Fin n → Pt) :
    T.sourceField A n α p =
      ∑' m : ℕ, coefficientRgSourceTaylorSum (m + 1)
        (fun e => T.correctedSource (List.ofFn fun i => (e i).val) n α p) A := rfl

/-- The vacuum function retains both the original UV term and the connected
cutoff correction, with the same based convention. -/
theorem uvSource_reduction {E : Finset CoefficientRgEdge} (A : CoefficientRgFiniteSource E) :
    T.uvSource A = coefficientRgFirstStepUltravioletSource T.bulk E A +
      ∑' m : ℕ, coefficientRgSourceTaylorSum (m + 1)
        (fun e => connectedScalar (pairing T) (input T) (List.ofFn fun i => (e i).val)) A := rfl

/-- The positive-order field and full UV Taylor sums are directly available
at the same trajectory from the transfer statement. -/
theorem corrected_taylor {a c K : Pos} {r : ℝ≥0} (h : Corrected T a c K r) :
    (∀ n α p, Taylor r (fun _ e => T.correctedSource (List.ofFn e) n α p)
      (fun _ A => T.sourceField A n α p)) ∧
    Taylor r (fun _ e => uv T e) (fun _ A => T.uvSource A) :=
  h.2.2.2

/-- The labelled Taylor reconstruction also gives the sum grouped by
order that the finite-support source functional consumes. -/
theorem Taylor.hasSum_orders {r : ℝ≥0}
    {W : (m : ℕ) → (Fin (m+1) → CoefficientRgEdge) → ℂ}
    {G : ∀ E : Finset CoefficientRgEdge, CoefficientRgFiniteSource E → ℂ}
    (h : Taylor r W G) {E : Finset CoefficientRgEdge} (A : CoefficientRgFiniteSource E)
    (hA : ‖A‖ < (r : ℝ)) :
    HasSum (fun m : ℕ => coefficientRgSourceTaylorSum (m + 1)
      (fun e => W m (fun i => (e i).val)) A) (G E A) := by
  apply (h.2 E A hA).2.sigma
  intro m
  simpa only [coefficientRgSourceTaylorSum] using
    (hasSum_fintype (fun e : Fin (m + 1) → E => W m (fun i => (e i).val) * ∏ i, A (e i)))

end
end TiltedIsing.Impl.RG.P188
end
