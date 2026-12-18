-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSexticCorrectionCarrier
public import TiltedIsing.Impl.RG.CoefficientRgSourceFirstStepTie
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSexticSelfSection
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionCoefficient
import Mathlib.Tactic.Ring

/-! # The tested one-pair plane sextic weight in the fixed label order -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann

private theorem raw_apply_cast (P : SourceRGRawKernel) {m n : ℕ} (h : m = n)
    (α : Fin n → JetLeg) (x : Fin n → Pt) :
    P m (α ∘ Fin.cast h) (x ∘ Fin.cast h) = P n α x := by
  subst n
  rfl

/-- At fixed ordered contracted and receiving labels, the sign of a
native unary sextic placement cancels the sign of its ordered primitive
readout. The actual contracted pairing and inverse sextic factorial
remain. The primitive coefficient can be a single retained history,
with its window ordering sign included in the support coefficient. -/
theorem physicalT3_planeSexticSelf_testedWeight_of_orderedChild
    [LinearOrder FieldOccurrence]
    {q n : ℕ} (hq : q = 1) (hn : n = 4)
    {a : GaussianOccurrenceFamily (Fin 1) (q + q + n)}
    {S : Finset (Fin (q + q) → JetLeg × Pt)}
    (v : PhysicalT3ProductionVertex a [] S)
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (α : Fin n → JetLeg) (x : Fin n → Pt)
    (h₆ : (a.words 0).length = 6) (full : Fin 6 → JetLeg × Pt)
    (σ : Equiv.Perm (Fin 6))
    (hchild : physicalT3PlaneChildWord α x v 0 = full ∘ σ ∘ Fin.cast h₆)
    (hm : mask 0 (Prod.fst ∘ physicalT3PlaneChildWord α x v 0))
    (hsign : (v.2.1.sign : ℂ) * a.wickSign = (σ.sign : ℂ))
    (K : Finset FieldOccurrence → ℂ) (p : Fin 2 → ℝ × ℝ) (test : ℂ) :
    let P := coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel K p)
    test * physicalT3ProductionVertexWeight mask g (fun _ => P) α x v =
      test * g (v.2.2.1.val ⟨0, by omega⟩) (v.2.2.1.val ⟨1, by omega⟩) *
        P 6 (Prod.fst ∘ full) (Prod.snd ∘ full) / (Nat.factorial 6 : ℂ) := by
  subst q n
  intro P
  let child (i : Fin 1) :=
    sourceRGRawMaskedInput a mask (fun _ => P) i
      (Prod.fst ∘ physicalT3PlaneChildWord α x v i)
      (Prod.snd ∘ physicalT3PlaneChildWord α x v i)
  have hfactor :
      physicalT3ProductionVertexWeight mask g (fun _ => P) α x v =
        physicalT3PlaneVertexFactor g v * child 0 := by
    unfold physicalT3ProductionVertexWeight physicalT3PlaneVertexFactor jetKernelOneStepInputProduct
    change _ * (_ * ((∏ i : Fin 1, child i) * _)) = _
    rw [Fin.prod_univ_one]
    ring
  have hvalue : child 0 = P 6 (Prod.fst ∘ (full ∘ σ)) (Prod.snd ∘ (full ∘ σ)) := by
    unfold child
    rw [sourceRGRawMaskedInput, ite_eq_left hm, hchild]
    exact raw_apply_cast P h₆ (Prod.fst ∘ (full ∘ σ)) (Prod.snd ∘ (full ∘ σ))
  have hp : P 6 (Prod.fst ∘ (full ∘ σ)) (Prod.snd ∘ (full ∘ σ)) =
      (σ.sign : ℂ) * P 6 (Prod.fst ∘ full) (Prod.snd ∘ full) :=
    physicalT3_planeOuterPrimitive_perm K p 6 (Prod.fst ∘ full) (Prod.snd ∘ full) σ
  rw [hfactor, hvalue, hp, physicalT3_planeSexticSelf_vertexFactor_eq_pairing g v h₆, hsign]
  rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h] <;> ring

/-- On the actual lower correction window the labelled address
produces the same normalized lower factor and signed ordered primitive
for every allowed placement of the six input labels. The test can
include the upper pairing and any complete or truncated sample. -/
theorem physicalT3_planeSexticSelf_labelledWeight
    [LinearOrder FieldOccurrence]
    (order : (Σ _ : Fin 1, Fin 6) ≃ Fin 6) (full : Fin 6 → JetLeg × Pt)
    (hB : ∀ j, j.val < 1 → (full j).1.1.val % 2 = 0)
    (hW : ∀ j, 1 ≤ j.val → j.val < 2 → (full j).1.1.val % 2 ≠ 0)
    (F : PhysicalT3PlaneShellCutoff) (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (K : Finset FieldOccurrence → ℂ) (p : Fin 2 → ℝ × ℝ) :
    let D := physicalT3QuarticCorrectionDatum (r := 1) (q := 1) (by decide)
      (fun _ => 4) (fun _ => by decide) order (Prod.fst ∘ full) hB hW
    let d := D.val
    let z (i : Fin (d.pairs+d.pairs)) :=
      full (Fin.castAdd 4 (Fin.cast (congrArg₂ (· + ·) D.property.1 D.property.1) i))
    let ext (i : Fin d.external) := full (Fin.natAdd 2 (Fin.cast D.property.2 i))
    let P := coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel K p)
    (∃ c : JetKernelOneStepCanonicalSelfIndex, c.1 = 4 ∧ c.2.1.val = 0 ∧ c.datum = d) ∧
      ∀ (_ : z ∈ F.internal d.pairs)
        (hist : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex),
      ∃ v : PhysicalT3ProductionVertex d.family [] (F.internal d.pairs),
        v.2.2.1.val = z ∧ v.2.2.2 = hist ∧
        ∀ test : ℂ,
          test * physicalT3ProductionVertexWeight d.mask g (fun _ => P)
            (Prod.fst ∘ ext) (Prod.snd ∘ ext) v =
          test * g (full 0) (full 1) * P 6 (Prod.fst ∘ full) (Prod.snd ∘ full) /
            (Nat.factorial 6 : ℂ) := by
  intro D d z ext P
  obtain ⟨hcanon, hv⟩ := physicalT3_planeSexticSelf_address_of_labels order full hB hW F
  refine ⟨hcanon, ?_⟩
  intro hz hist
  obtain ⟨v, hZ, hhist, hm, hs, hword⟩ := hv hz hist
  refine ⟨v, hZ, hhist, ?_⟩
  intro test
  have hchild : physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v 0 =
      full ∘ unarySexticOrder order ∘ Fin.cast (d.length 0) := funext hword
  have hw := physicalT3_planeSexticSelf_testedWeight_of_orderedChild D.property.1 D.property.2
    v d.mask g (Prod.fst ∘ ext) (Prod.snd ∘ ext) (d.length 0)
    full (unarySexticOrder order) hchild hm hs K p test
  rw [hZ] at hw
  exact hw

end TiltedIsing.Impl.RG.Packet3
