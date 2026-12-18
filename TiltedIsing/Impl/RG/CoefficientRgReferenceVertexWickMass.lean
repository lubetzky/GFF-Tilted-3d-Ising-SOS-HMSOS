-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceVertexWickMoment
public import TiltedIsing.Impl.RG.CoefficientRgReferenceShiftedWickMass
public import TiltedIsing.Impl.RG.JetKernelTreeShellControl
import TiltedIsing.Impl.RG.CoefficientRgReferenceQuarticJointMoment
import TiltedIsing.Impl.RG.JetKernelMoments
import TiltedIsing.Impl.RG.DiracParityIncidenceBridge
import Mathlib.Tactic

/-! # Absolute spatial sums for a fixed inherited Wick datum -/

public section

namespace TiltedIsing.Impl.RG

open Classical
open scoped BigOperators

/-- A finite incoming vertex has an absolute first diameter moment
with respect to any specified pin in its original word. -/
theorem JetKernel.FiniteAt.vertexPinned_diameter_summable
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s : ℝ} (hK : K.FiniteAt κ ρ s)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    {N : ℕ} (hN : 2 ≤ N) (a : Fin N → JetLeg) (pin : Fin N) :
    Summable (fun x : {x : Fin N → ℤ × ℤ // x pin = 0} =>
      (1 + (jetPositionDiameter x.val : ℝ)) * ‖K.value N a x.val‖) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  let E := jetAnchorShiftEquiv (n + 1) pin
  let F (x : JetAnchoredPositionTupleAt (n + 1) pin) :=
    (1 + (jetPositionDiameter x.val : ℝ)) * ‖K.value (n + 2) a x.val‖
  change Summable F
  apply E.summable_iff.mp
  have H := (hK.pinned_summable hκ.le hρ hs n a).add
    (hK.diameter_moment_summable hκ hρ hs n a 1 (by decide))
  refine H.congr fun x => ?_
  have hx : (E x).val = fun i => x.val i + -x.val pin := by
    funext i
    exact sub_eq_add_neg _ _
  change _ = (1 + (jetPositionDiameter (E x).val : ℝ)) * ‖K.value (n + 2) a (E x).val‖
  rw [hx, jetPositionDiameter_translate, K.norm_translate, pow_one]
  ring

private theorem referencePinnedWord_norm_le_diameter {N : ℕ}
    (pin : Fin N) (x : {x : Fin N → ℤ × ℤ // x pin = 0}) (i : Fin N) :
    ‖x.val i‖ ≤ (jetPositionDiameter x.val : ℝ) := by
  have h := Finset.le_sup (s := Finset.univ)
    (f := fun j : Fin N × Fin N => ‖rgIntegerDisplacement (x.val j.1 - x.val j.2)‖₊)
    (Finset.mem_univ (i, pin))
  change ‖rgIntegerDisplacement (x.val i - x.val pin)‖ ≤ (jetPositionDiameter x.val : ℝ) at h
  simpa [x.property, rgIntegerDisplacement, Prod.norm_def, Int.norm_eq_abs] using h

/-- For a fixed selected contraction and complete label word, all
center and internal position sums of the actual normalized spatial
slope test converge absolutely. The shell's primitive first moments
and the finite incoming jet norms suffice at this fixed datum.
(§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem coefficientRgReferenceWickMomentAt_summable_of_shellControl
    {p : Fin 2 → ℝ × ℝ} {r q : ℕ}
    (A : GaussianOccurrenceFamily (Fin r) (q + q + 2))
    (pivot : (i : Fin r) → Fin (A.words i).length) (root : Fin r)
    (hword : ∀ i, 2 ≤ (A.words i).length) (heven : ∀ i, Even (A.words i).length)
    (mask : (i : Fin r) → (Fin (A.words i).length → JetLeg) → Prop)
    (K : Fin r → JetKernel p) {g : JetKernelOneStepPairingData p}
    {κ ρ s c₁ cΓ : ℝ} (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hK : ∀ i, (K i).FiniteAt κ ρ s)
    (a : Fin (q + q + 2) → JetLeg) (test : (ℤ × ℤ) → ℂ) {B : ℝ}
    (ht : ∀ z, ‖test z‖ ≤ B * (1 + ‖z‖)) :
    Summable (fun y : A.PinnedVertexPositions pivot root (ℤ × ℤ) =>
      coefficientRgReferenceWickMomentAt A mask K g a test
        ((A.vertexPositionEquiv pivot root (ℤ × ℤ)).symm y).val) := by
  let _ : Nonempty (Fin r) := ⟨root⟩
  let Y (i : Fin r) := {z : Fin (A.words i).length → ℤ × ℤ // z (pivot i) = 0}
  let X := A.PinnedVertexPositions pivot root (ℤ × ℤ)
  let ext := Fin.natAdd (q + q) (1 : Fin 2)
  let v := A.owner ext
  let x (y : X) := ((A.vertexPositionEquiv pivot root (ℤ × ℤ)).symm y).val
  let C (y : X) := jetKernelOneStepCovariance g.value
    (fun j => (a (Fin.castAdd 2 j), x y (Fin.castAdd 2 j)))
  let W (i : Fin r) (z : Y i) := jetKernelOneStepMaskedInput A mask K i (a ∘ (A.words i).get) z.val
  let W₀ (inner : (i : Fin r) → Y i) := ∏ i, W i (inner i)
  let P (y : X) := ∏ i, W i (y.2 i) * renormalizedLatticeCharacter
    (jetWordMomentum p (a ∘ (A.words i).get)) (y.1.val i)
  let off (inner : (i : Fin r) → Y i) (j : Fin (q + q + 2)) :=
    (inner (A.owner j)).val (A.wordSlot j)
  let U (inner : (i : Fin r) → Y i) := ∏ i, (1 + (jetPositionDiameter (inner i).val : ℝ))
  let M (i : Fin r) (z : Y i) := (1 + (jetPositionDiameter z.val : ℝ)) * ‖W i z‖
  have hM (i : Fin r) : Summable (M i) := by
    change Summable (fun z : Y i => (1 + (jetPositionDiameter z.val : ℝ)) *
      ‖jetKernelOneStepMaskedInput A mask K i (a ∘ (A.words i).get) z.val‖)
    by_cases hi : mask i (a ∘ (A.words i).get)
    · simp only [jetKernelOneStepMaskedInput, ite_eq_left hi]
      exact (hK i).vertexPinned_diameter_summable hκ hρ S.scale_pos
        (hword i) (a ∘ (A.words i).get) (pivot i)
    · simp [jetKernelOneStepMaskedInput, hi]
  have hU : Summable (fun inner => U inner * ‖W₀ inner‖) := by
    simp only [U, W₀, norm_prod, ← Finset.prod_mul_distrib]
    exact (jetKernelOneStep_fintype_product_rows M (fun i => ∑' z, M i z)
      (fun _ _ => by dsimp [M]; positivity) hM (fun _ => le_rfl)).1
  have hone (inner : (i : Fin r) → Y i) : 1 ≤ U inner := by
    calc
      _ = ∏ _i : Fin r, (1 : ℝ) := by simp
      _ ≤ U inner := Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
        (fun _ _ => le_add_of_nonneg_right (by positivity))
  have hoff (inner : (i : Fin r) → Y i) (j : Fin (q + q + 2)) : ‖off inner j‖ ≤ U inner := by
    let i := A.owner j
    let d (v : Fin r) := 1 + (jetPositionDiameter (inner v).val : ℝ)
    have hprod : 1 ≤ ∏ v ∈ Finset.univ.erase i, d v := by
      calc
        _ = ∏ _v ∈ Finset.univ.erase i, (1 : ℝ) := by simp
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
          (fun _ _ => le_add_of_nonneg_right (by positivity))
    refine (referencePinnedWord_norm_le_diameter (pivot (A.owner j)) (inner (A.owner j))
      (A.wordSlot j)).trans ?_
    calc
      _ ≤ d i := le_add_of_nonneg_left zero_le_one
      _ ≤ d i * ∏ v ∈ Finset.univ.erase i, d v := by
        exact le_mul_of_one_le_right (by dsimp [d]; positivity) hprod
      _ = U inner := Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i)
  let T (σ : Equiv.Perm (Fin q)) (y : X) :=
    (jetKernelOneStepDatumNormalization A * (P y * (A.wickSign *
      (if (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤
        then gaussianMomentCoefficient (C y) σ else 0)))) * test (x y ext)
  have hT (σ : Equiv.Perm (Fin q)) : Summable (T σ) := by
    by_cases hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤
    · let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc
      let b (i : Fin q) := Fin.castAdd 2 (Fin.castAdd q (σ i))
      let c (i : Fin q) := Fin.castAdd 2 (Fin.natAdd q i)
      let δ (inner) (i : Fin q) := off inner (b i) - off inner (c i)
      let f (i : Fin q) (z : ℤ × ℤ) := g.value (a (b i), z) (a (c i), 0)
      have hA : Summable (fun inner => (1 + ‖off inner ext‖ + ∑ i, ‖δ inner i‖) * ‖W₀ inner‖) := by
        refine (hU.mul_left (2 + 2 * (q : ℝ))).of_nonneg_of_le (fun _ => by positivity) ?_
        intro inner
        have hδ (i : Fin q) : ‖δ inner i‖ ≤ 2 * U inner := by
          exact (norm_sub_le _ _).trans (by linarith [hoff inner (b i), hoff inner (c i)])
        have hsum : (∑ i, ‖δ inner i‖) ≤ (q : ℝ) * (2 * U inner) := by
          simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
            (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin q))) (fun i _ => hδ i))
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith [hone inner, hoff inner ext]) (norm_nonneg _)
      have H := G.shiftedMoment_summable v W₀ δ (fun inner => off inner ext) f hA
        (fun i => S.line_firstMoment_summable hκ (a (b i)) (a (c i)))
      let E : X → ((i : Fin r) → Y i) × DiracAnchoredPositions G := fun y => (y.2, y.1)
      have hE : Function.Injective E := fun _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      have hf (y : X) (i : Fin q) : C y (σ i) i = f i (G.increments y.1 i + δ y.2 i) := by
        let z := x y (b i) - x y (c i)
        have hz : z = G.increments y.1 i + δ y.2 i := by
          change off y.2 (b i) + y.1.val (A.owner (b i)) -
            (off y.2 (c i) + y.1.val (A.owner (c i))) =
            y.1.val (A.owner (b i)) - y.1.val (A.owner (c i)) + δ y.2 i
          dsimp [δ]
          abel
        rw [← hz]
        change g.value (a (b i), x y (b i)) (a (c i), x y (c i)) = g.value (a (b i), z) (a (c i), 0)
        simpa only [z, sub_eq_add_neg, add_neg_cancel] using
          (g.translate (-x y (c i)) (a (b i), x y (b i)) (a (c i), x y (c i))).symm
      apply Summable.of_norm
      refine ((H.comp_injective hE).mul_left
        (‖jetKernelOneStepDatumNormalization A‖ * ‖A.wickSign‖ * ‖(Equiv.Perm.sign σ : ℂ)‖ * B)).of_nonneg_of_le
        (fun _ => norm_nonneg _) ?_
      intro y
      simp only [T, ite_eq_left hc, gaussianMomentCoefficient, norm_mul, norm_prod, hf]
      have hP : ‖P y‖ = ‖W₀ y.2‖ := by
        simp only [P, W₀, norm_prod, norm_mul, renormalizedLatticeCharacter_norm, mul_one]
      rw [hP]
      have htest : ‖test (x y ext)‖ ≤ B * (1 + ‖y.1.val v + off y.2 ext‖) := by
        have hsite : x y ext = off y.2 ext + y.1.val v := rfl
        rw [add_comm (y.1.val v), ← hsite]
        exact ht _
      change _ ≤ _ * ((1 + ‖y.1.val v + off y.2 ext‖) * ‖W₀ y.2‖ *
        ∏ i, ‖f i (G.increments y.1 i + δ y.2 i)‖)
      exact (mul_le_mul_of_nonneg_left htest (by positivity)).trans (by ring_nf; exact le_rfl)
    · simp [T, hc]
  have H : Summable (fun y => ∑ σ : Equiv.Perm (Fin q), T σ y) :=
    summable_sum (fun σ _ => hT σ)
  refine H.congr fun y => ?_
  rw [coefficientRgReferenceWickMomentAt_vertexPositions A pivot root heven mask K g a test y]
  change (∑ σ, T σ y) = jetKernelOneStepDatumNormalization A * (P y * (A.wickSign * _)) * test (x y ext)
  simp only [T, Finset.mul_sum, Finset.sum_mul]
  rfl

/-- The original external pin has an absolutely summable normalized
two-leg row. This discharges the spatial summability input for
`GaussianOccurrenceFamily.tsum_eq_vertexPositions_at_external_of_summable`
at each fixed selected datum and complete label word. -/
theorem coefficientRgReferenceWickMomentAt_externallyPinned_summable_of_shellControl
    {p : Fin 2 → ℝ × ℝ} {r q : ℕ}
    (A : GaussianOccurrenceFamily (Fin r) (q + q + 2))
    (pivot : (i : Fin r) → Fin (A.words i).length)
    (hword : ∀ i, 2 ≤ (A.words i).length) (heven : ∀ i, Even (A.words i).length)
    (mask : (i : Fin r) → (Fin (A.words i).length → JetLeg) → Prop)
    (K : Fin r → JetKernel p) {g : JetKernelOneStepPairingData p}
    {κ ρ s c₁ cΓ : ℝ} (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hK : ∀ i, (K i).FiniteAt κ ρ s)
    (a : Fin (q + q + 2) → JetLeg) (test : (ℤ × ℤ) → ℂ) {B : ℝ}
    (ht : ∀ z, ‖test z‖ ≤ B * (1 + ‖z‖)) :
    Summable (fun z : (Fin (q + q) → ℤ × ℤ) × (ℤ × ℤ) =>
      coefficientRgReferenceWickMomentAt A mask K g a test (Fin.append z.1 ![0, z.2])) := by
  let pin := Fin.natAdd (q + q) (0 : Fin 2)
  let root := A.owner pin
  let atPin := A.vertexPivotsAt pivot pin
  have hpin : (A.words root).get (atPin root) = pin := by
    change (A.words (A.owner pin)).get (Function.update pivot (A.owner pin) (A.wordSlot pin)
      (A.owner pin)) = pin
    rw [Function.update_self, A.get_wordSlot]
  let X := {z : Fin (q + q + 2) → ℤ × ℤ // z ((A.words root).get (atPin root)) = 0}
  let P : ((Fin (q + q) → ℤ × ℤ) × (ℤ × ℤ)) ≃ X :=
    (referenceWickExternalPositionEquiv (q := q) (ℤ × ℤ)).trans
      (Equiv.subtypeEquivRight (fun z => show z pin = 0 ↔
        z ((A.words root).get (atPin root)) = 0 by rw [hpin]))
  let E := A.vertexPositionEquiv atPin root (ℤ × ℤ)
  let F := coefficientRgReferenceWickMomentAt A mask K g a test
  have h := coefficientRgReferenceWickMomentAt_summable_of_shellControl A atPin root
    hword heven mask K S hκ hρ hK a test ht
  have h' : Summable (fun z => F (E.symm (E (P z))).val) :=
    h.comp_injective (P.trans E).injective
  refine h'.congr fun z => ?_
  rw [E.symm_apply_apply]
  rfl

end TiltedIsing.Impl.RG
