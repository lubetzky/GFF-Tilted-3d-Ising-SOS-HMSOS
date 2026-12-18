-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionChainCanonical
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionChainProduct
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionCoefficient
import Mathlib.Tactic

/-! # Cancellation of within-child signs in a native chain weight -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

private theorem chainMaskedChildWeight {n q t : ℕ}
    {a : GaussianOccurrenceFamily (Fin (n+1)) (q+q+t)}
    {S : Finset (Fin (q+q) → JetLeg × Pt)} (v : PhysicalT3ProductionVertex a [] S)
    (mask : (i : Fin (n+1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (U : SourceWord → Raw) (ext : Fin t → JetLeg × Pt) (i : Fin (n+1))
    {k : ℕ} (hk : (a.words i).length = k) (Y : Fin k → JetLeg × Pt)
    (hY : physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v i = Y ∘ Fin.cast hk)
    (hmask : mask i (Prod.fst ∘ physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v i)) :
    let W := physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v i
    sourceRGRawMaskedInput a mask (fun j => U (subword [] v.1 j)) i
      (Prod.fst ∘ W) (Prod.snd ∘ W) = U [] k (Prod.fst ∘ Y) (Prod.snd ∘ Y) := by
  intro W
  have hw : W = Y ∘ Fin.cast hk := hY
  rw [sourceRGRawMaskedInput, ite_eq_left hmask, hw]
  subst k
  rfl

private theorem chainSign_sq (s : ℤˣ) : (s : ℂ)^2 = 1 := by
  rcases Int.units_eq_one_or s with h | h <;> norm_num [h]

/-- Once the signed concatenation has been read in reference slots, the
physical primitive and compensator antisymmetries cancel the original
within-child signs. This equality retains the native factorials and
the original upper test. -/
theorem physicalT3_chainWeight_of_wordOrder_and_vertexFactor
    [LinearOrder FieldOccurrence] {p : Fin 2 → ℝ × ℝ}
    {n q t : ℕ} {length : Fin 4 → ℕ} {a : GaussianOccurrenceFamily (Fin (n+1)) (q+q+t)}
    {S : Finset (Fin (q+q) → JetLeg × Pt)} (v : PhysicalT3ProductionVertex a [] S)
    (orb : PhysicalT3LabelledCorrectionOrbit length n)
    (mask : (i : Fin (n+1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (ext : Fin t → JetLeg × Pt)
    (K : Finset FieldOccurrence → ℂ) (J : JetKernel p)
    (primitive : Fin 4 → JetLeg × Pt)
    (quad : (Σ l : Fin 4, Fin (length l)) → Fin 2 → JetLeg × Pt)
    (hlen₀ : (a.words (orb.1 none)).length = 4)
    (hlen₂ : ∀ s, (a.words (orb.1 (some s))).length = 2)
    (hw₀ : physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v (orb.1 none) =
      primitive ∘ orb.2.1 ∘ Fin.cast hlen₀)
    (hw₂ : ∀ s, physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v
      (orb.1 (some s)) = quad s ∘ orb.2.2 s ∘ Fin.cast (hlen₂ s))
    (hm : ∀ i, mask i (Prod.fst ∘ physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v i))
    (lineProduct test u z : ℂ)
    (hf : physicalT3PlaneVertexFactor g v =
      ((n+1).factorial : ℂ)⁻¹ * ((Nat.factorial 4 : ℂ) * (Nat.factorial 2 : ℂ)^n)⁻¹ *
      ((-1 : ℂ)^n * lineProduct) *
      ((orb.2.1.sign : ℂ) * ∏ s, ((orb.2.2 s).sign : ℂ))) :
    let P := coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel K p)
    let U : SourceWord → Raw := fun _ m b x =>
      (if m = 4 then u * P m b x else 0) + (if m = 2 then z * J.value m b x else 0)
    test * physicalT3ProductionVertexWeight mask g U (Prod.fst ∘ ext) (Prod.snd ∘ ext) v =
      (u * z^n) * (((n+1).factorial : ℂ)⁻¹ *
        ((Nat.factorial 4 : ℂ) * (Nat.factorial 2 : ℂ)^n)⁻¹ *
        ((-1 : ℂ)^n * lineProduct) *
        P 4 (Prod.fst ∘ primitive) (Prod.snd ∘ primitive) *
        (∏ s, J.value 2 (Prod.fst ∘ quad s) (Prod.snd ∘ quad s)) * test) := by
  intro P U
  let Y := physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v
  let child (i : Fin (n+1)) := sourceRGRawMaskedInput a mask (fun j => U (subword [] v.1 j))
    i (Prod.fst ∘ Y i) (Prod.snd ∘ Y i)
  let input₀ := P 4 (Prod.fst ∘ primitive) (Prod.snd ∘ primitive)
  let input₂ s := J.value 2 (Prod.fst ∘ quad s) (Prod.snd ∘ quad s)
  have h₀ : child (orb.1 none) = u * ((orb.2.1.sign : ℂ) * input₀) := by
    dsimp only [child]
    rw [chainMaskedChildWeight v mask U ext _ hlen₀ (primitive ∘ orb.2.1) hw₀ (hm _)]
    have h := physicalT3_planeOuterPrimitive_perm K p 4
      (Prod.fst ∘ primitive) (Prod.snd ∘ primitive) orb.2.1
    simp only [U, ite_true, show (4 : ℕ) ≠ 2 by decide, ite_false, add_zero]
    simpa only [Function.comp_assoc, input₀, P] using congrArg (fun x : ℂ => u * x) h
  have h₂ s : child (orb.1 (some s)) = z * (((orb.2.2 s).sign : ℂ) * input₂ s) := by
    dsimp only [child]
    rw [chainMaskedChildWeight v mask U ext _ (hlen₂ s) (quad s ∘ orb.2.2 s) (hw₂ s) (hm _)]
    have h := J.antisymmetric 2 (Prod.fst ∘ quad s) (Prod.snd ∘ quad s) (orb.2.2 s)
    simp only [U, ite_true, show (2 : ℕ) ≠ 4 by decide, ite_false, zero_add]
    simpa only [Function.comp_assoc, input₂] using congrArg (fun x : ℂ => z * x) h
  have hprod : physicalT3ProductionVertexWeight mask g U (Prod.fst ∘ ext) (Prod.snd ∘ ext) v =
      physicalT3PlaneVertexFactor g v * (∏ i, child i) := by
    unfold physicalT3ProductionVertexWeight physicalT3PlaneVertexFactor jetKernelOneStepInputProduct
    change _ * (_ * ((∏ i, child i) * _)) = _ * (∏ i, child i)
    ring
  have hcard : Fintype.card (Σ l : Fin 4, Fin (length l)) = n := by
    have h := Fintype.card_congr orb.1
    simp only [Fintype.card_option, Fintype.card_fin] at h
    omega
  let s := (orb.2.1.sign : ℂ) * ∏ s, ((orb.2.2 s).sign : ℂ)
  have hs : s^2 = 1 := by
    dsimp only [s]
    rw [mul_pow, chainSign_sq, one_mul, ← Finset.prod_pow]
    simp only [chainSign_sq, Finset.prod_const_one]
  rw [hprod, hf, ← Equiv.prod_comp orb.1 child, Fintype.prod_option, h₀]
  simp_rw [h₂]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard]
  calc
    _ = (u * z^n) * (((n+1).factorial : ℂ)⁻¹ *
        ((Nat.factorial 4 : ℂ) * (Nat.factorial 2 : ℂ)^n)⁻¹ *
        ((-1 : ℂ)^n * lineProduct) * input₀ * (∏ s, input₂ s) * test) * s^2 := by
      dsimp only [s]
      ring
    _ = _ := by rw [hs, mul_one]

end TiltedIsing.Impl.RG.Packet3
