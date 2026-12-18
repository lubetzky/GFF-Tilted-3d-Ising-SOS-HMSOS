-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteCanonicalTwoLeg
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteQuadraticSeed
import TiltedIsing.Impl.RG.JetKernelOneStepWickFubini
import Mathlib.Tactic

/-! # Coefficients of the signed shell-one plaquette contraction -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG

private theorem onePairCumulant
    (A : GaussianOccurrenceFamily (Fin 1) (1 + 1 + 2)) (M : Matrix (Fin 1) (Fin 1) ℂ) :
    renormalizedVertexCumulant A M = A.wickSign * M 0 0 := by
  have heven (i : Fin 1) : Even (A.words i).length := by
    rw [Fin.eq_zero i, jetKernelOneStep_single_word_length A]
    decide
  have hconn : (diracWickContractionGraph A.blackVertex A.whiteVertex
      (1 : Equiv.Perm (Fin 1))).reachableSetoid = ⊤ := by
    ext i j
    cases Subsingleton.elim i j
    simp
  letI oneMatching : Unique (Equiv.Perm (Fin 1)) := ⟨⟨1⟩, fun _ => Subsingleton.elim _ _⟩
  rw [jetKernelOneStep_cumulant_eq_wick_graph_sum A heven, Fintype.sum_unique]
  change A.wickSign * (if (diracWickContractionGraph A.blackVertex A.whiteVertex
    (1 : Equiv.Perm (Fin 1))).reachableSetoid = ⊤ then gaussianMomentCoefficient M 1 else 0) = _
  rw [ite_eq_left hconn]
  simp [gaussianMomentCoefficient]

/-- The original mask on the complete Wick word, with the fast pair
first and the two retained occurrences last. -/
@[expose] noncomputable def printedPreparedPlaquetteOrderedMask
    (i : PrintedPreparedPlaquetteOnePair) (v : Fin 4 → JetLeg × Position) : Prop :=
  let d := i.val.datum
  let h : d.pairs + d.pairs + d.external = 4 := by
    rw [(plaquetteOnePair_degrees i).1, (plaquetteOnePair_degrees i).2]
  d.mask 0 (fun j => (v (Fin.cast h ((d.family.words 0).get j))).1)

/-- Ordered one-pair coefficient before projection onto the exterior output. -/
@[expose] noncomputable def printedPreparedPlaquetteOrderedCoefficient
    (D : InfraredShellData) (a : ℝ) (v : Fin 4 → JetLeg × Position) : ℂ :=
  (printedPreparedBareTerm a .plaquette).value 4 (fun j => (v j).1) (fun j => (v j).2) *
    ((chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))).value (v 0) (v 1)

private theorem onePairMasked_value
    (g : JetKernelOneStepPairingData chartCellFermi) (K : JetKernel chartCellFermi)
    (A : GaussianOccurrenceFamily (Fin 1) (1 + 1 + 2))
    (mask : (i : Fin 1) → (Fin (A.words i).length → JetLeg) → Prop)
    (α : Fin 2 → JetLeg) (x : Fin 2 → Position) :
    jetKernelOneStepAlternatingContraction A g.value (jetKernelOneStepMaskedInput A mask (fun _ => K)) α x =
      (1 / 24 : ℂ) * ∑ π : Equiv.Perm (Fin 2), (Equiv.Perm.sign π : ℂ) *
        ∑' f : Fin 2 → JetLeg × Position,
          let v := Fin.append f (fun j => (α (π j), x (π j)))
          if mask 0 (fun j => (v ((A.words 0).get j)).1) then
            K.value 4 (fun j => (v j).1) (fun j => (v j).2) * g.value (v 0) (v 1) else 0 := by
  let V := jetKernelOneStepMaskedInput A mask (fun _ => K)
  have hnorm : jetKernelOneStepDatumNormalization A = (1 / 12 : ℂ) := by
    simp only [jetKernelOneStepDatumNormalization, Fin.prod_univ_one,
      jetKernelOneStep_single_word_length A]
    norm_num [Nat.factorial_succ]
  unfold jetKernelOneStepAlternatingContraction jetKernelOneStepAlternating
    jetKernelOneStepNormalizedContraction jetKernelOneStepContraction
  rw [hnorm]
  calc
    _ = (1 / 2 : ℂ) * ∑ π : Equiv.Perm (Fin 2), (1 / 12 : ℂ) *
        ((Equiv.Perm.sign π : ℂ) * ∑' f : Fin 2 → JetLeg × Position,
          let v := Fin.append f (fun j => (α (π j), x (π j)))
          if mask 0 (fun j => (v ((A.words 0).get j)).1) then
            K.value 4 (fun j => (v j).1) (fun j => (v j).2) * g.value (v 0) (v 1) else 0) := by
      norm_num [Nat.factorial_succ]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [mul_left_comm]
      refine congrArg ((1 / 12 : ℂ) * ·) (congrArg ((Equiv.Perm.sign π : ℂ) * ·)
        (tsum_congr fun f => ?_))
      let v : Fin 4 → JetLeg × Position := Fin.append f (fun j => (α (π j), x (π j)))
      have hcov : (jetKernelOneStepCovariance g.value f) 0 0 = g.value (v 0) (v 1) := rfl
      have hmatch : jetWickMatchingTerm A g.value V (1 : Equiv.Perm (Fin 1)) v =
          jetKernelOneStepInputProduct A V v * g.value (v 0) (v 1) := by
        have hconn : (diracWickContractionGraph A.blackVertex A.whiteVertex
            (1 : Equiv.Perm (Fin 1))).reachableSetoid = ⊤ := by
          ext i j
          cases Subsingleton.elim i j
          simp
        rw [jetWickMatchingTerm, ite_eq_left hconn]
        simp only [gaussianMomentCoefficient, Equiv.Perm.sign_one, Units.val_one,
          Int.cast_one, one_mul, Fin.prod_univ_one]
        rfl
      change jetKernelOneStepInputProduct A V v *
        renormalizedVertexCumulant A (jetKernelOneStepCovariance g.value f) = _
      rw [onePairCumulant, hcov, mul_left_comm, ← hmatch]
      exact printedPrepared_onePair_wickSign_mul_matching g K A mask v
    _ = _ := by rw [← Finset.mul_sum]; ring

private theorem onePairMasked_value_cast
    (g : JetKernelOneStepPairingData chartCellFermi) (K : JetKernel chartCellFermi)
    {p n : ℕ} (hp : p = 1) (hn : n = 2) (h : p + p + n = 4)
    (A : GaussianOccurrenceFamily (Fin 1) (p + p + n))
    (mask : (i : Fin 1) → (Fin (A.words i).length → JetLeg) → Prop)
    (α : Fin 2 → JetLeg) (x : Fin 2 → Position) :
    jetKernelOneStepAlternatingContraction A g.value (jetKernelOneStepMaskedInput A mask (fun _ => K))
        (α ∘ Fin.cast hn) (x ∘ Fin.cast hn) =
      (1 / 24 : ℂ) * ∑ π : Equiv.Perm (Fin 2), (Equiv.Perm.sign π : ℂ) *
        ∑' f : Fin 2 → JetLeg × Position,
          let v := Fin.append f (fun j => (α (π j), x (π j)))
          if mask 0 (fun j => (v (Fin.cast h ((A.words 0).get j))).1) then
            K.value 4 (fun j => (v j).1) (fun j => (v j).2) * g.value (v 0) (v 1) else 0 := by
  subst p n
  change jetKernelOneStepAlternatingContraction A g.value
    (jetKernelOneStepMaskedInput A mask (fun _ => K)) α x = _
  exact onePairMasked_value g K A mask α x

/-- A normalized plaquette coefficient with the retained sites and jet
labels fixed. The same sign and mask as in the tested Wick sum act
before the internal sum. The coefficient includes the exterior
antisymmetrization but has no extra test factorial. -/
theorem printedPreparedPlaquette_normalizedOnePair_value
    (D : InfraredShellData) (a z : ℝ) (i : PrintedPreparedPlaquetteOnePair)
    (α : Fin 2 → JetLeg) (x : Fin 2 → Position) :
    (((printedPreparedTopOutput D a).term (.inr (.inl (i.val, .plaquette)))).normalize
      (1 + (z : ℂ))).value 2 α x =
      ((1 + (z : ℂ))⁻¹ / 24) * ∑ π : Equiv.Perm (Fin 2), (Equiv.Perm.sign π : ℂ) *
        ∑' f : Fin 2 → JetLeg × Position,
          let v := Fin.append f (fun j => (α (π j), x (π j)))
          if printedPreparedPlaquetteOrderedMask i v then
            printedPreparedPlaquetteOrderedCoefficient D a v else 0 := by
  let g : JetKernelOneStepPairingData chartCellFermi := (chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))
  let K := printedPreparedBareTerm a .plaquette
  have hp := (plaquetteOnePair_degrees i).1
  have hn := (plaquetteOnePair_degrees i).2
  let O := JetKernel.oneStepColorContraction g 1 i.val.datum (fun _ => K)
  change ((1 + (z : ℂ))⁻¹) ^ ((2 : ℕ) / 2) * O.value 2 α x = _
  rw [show (2 : ℕ) / 2 = 1 by decide, pow_one]
  have hcast (n : ℕ) (h : n = 2) :
      O.value 2 α x = O.value n (α ∘ Fin.cast h) (x ∘ Fin.cast h) := by
    subst n
    rfl
  have hvalue := JetKernel.oneStepColorContraction_value (p := chartCellFermi) g 1
    i.val.datum (fun _ => K) (α ∘ Fin.cast hn) (x ∘ Fin.cast hn)
  change O.value _ _ _ = _ at hvalue
  rw [hcast _ hn, hvalue]
  have h : i.val.datum.pairs + i.val.datum.pairs + i.val.datum.external = 4 := by rw [hp, hn]
  calc
    _ = (1 + (z : ℂ))⁻¹ *
      ((1 / 24 : ℂ) * ∑ π : Equiv.Perm (Fin 2), (Equiv.Perm.sign π : ℂ) *
        ∑' f : Fin 2 → JetLeg × Position,
          let v := Fin.append f (fun j => (α (π j), x (π j)))
          if printedPreparedPlaquetteOrderedMask i v then
            printedPreparedPlaquetteOrderedCoefficient D a v else 0) :=
      congrArg ((1 + (z : ℂ))⁻¹ * ·)
        (onePairMasked_value_cast g K hp hn h i.val.datum.family i.val.datum.mask α x)
    _ = _ := by ring

end TiltedIsing.Impl.Reference.GMT17Printed
