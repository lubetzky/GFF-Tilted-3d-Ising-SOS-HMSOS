-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionChainFibre
import Mathlib.Tactic

/-! # The labelled fibre weight on the original physical section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Transfer

/-- On a colour-preserving assignment the native selected covariances,
the localized quadratic coefficients and the upper receiving tests
are the factors of the original signed Neumann summand. -/
theorem physicalT3_sectionNeumannWeight_eq_nativeChainProduct
    {m : ℕ} (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    (V : Finset Pt) (ix : Fin m ≃ JetLeg × V) (length : Fin 4 → ℕ)
    (start : Fin 4 → Fin m) (path : (l : Fin 4) → PhysicalT3NeumannChain (Fin m) (length l))
    (test : Fin 4 → Fin m → ℂ) :
    let C := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix
    let J := vacuumPlanarSpatial_windowCompensator P V ix
    let g := (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)).value
    let Q := (JetKernel.localize O.shell.p P.s0.val (coefficientRgCompensatingJet P.y)).value
    let color (i : Fin m) := decide ((ix i).1.1.val % 2 = 0)
    let black := color ∘ start
    let value := physicalT3ChainSlotValue length black start path
    let coord (i : Fin m) : JetLeg × Pt := ((ix i).1, (ix i).2.val)
    let val := coord ∘ value
    let quad (s : Σ l : Fin 4, Fin (length l)) (j : Fin 2) :=
      val (.inr (s, decide (j = 0)))
    (∀ l j, color (path l j).1 = !black l ∧ color (path l j).2 = black l) →
    (∏ l, physicalT3NeumannChainWeight C J (black l) (test l) (length l) (start l) (path l)) =
      (-1 : ℂ)^(∑ l, length l) *
      (∏ s : Σ l : Fin 4, Fin (length l),
        g (val (physicalT3ChainContractedSlot length black s true))
          (val (physicalT3ChainContractedSlot length black s false))) *
      (∏ s, Q 2 (Prod.fst ∘ quad s) (Prod.snd ∘ quad s)) *
      (∏ l, test l (value (physicalT3ChainReceivingSlot length black l))) := by
  intro C J g Q color black value coord val quad h
  have hJ (s : Σ l : Fin 4, Fin (length l)) :
      J (value (.inr (s,true))) (value (.inr (s,false))) =
        Q 2 (Prod.fst ∘ quad s) (Prod.snd ∘ quad s) := by
    have hw : color (value (.inr (s,false))) = false := by
      obtain ⟨l,j⟩ := s
      rcases h l j with ⟨h₁,h₂⟩
      change color (if false = black l then (path l j).2 else (path l j).1) = false
      cases hc : black l
      · simpa only [hc, ite_true] using h₂
      · simpa only [hc, Bool.not_true, Bool.false_eq_true, ite_false] using h₁
    have hw' : (ix (value (.inr (s,false)))).1.1.val % 2 ≠ 0 := of_decide_eq_false hw
    have hleg : Prod.fst ∘ quad s =
        ![(ix (value (.inr (s,true)))).1,(ix (value (.inr (s,false)))).1] := by
      funext j
      fin_cases j <;> rfl
    have hsite : Prod.snd ∘ quad s =
        ![(ix (value (.inr (s,true)))).2.val,(ix (value (.inr (s,false)))).2.val] := by
      funext j
      fin_cases j <;> rfl
    rw [hleg, hsite]
    exact physicalT3_windowCompensator_apply_eq_localize P O.shell.p V ix
      (value (.inr (s,true))) (value (.inr (s,false))) hw'
  have hp : (∏ s : Σ l : Fin 4, Fin (length l), J (value (.inr (s,true))) (value (.inr (s,false)))) =
      ∏ s, Q 2 (Prod.fst ∘ quad s) (Prod.snd ∘ quad s) :=
    Finset.prod_congr rfl fun s _ => hJ s
  refine (physicalT3_neumannChainsWeight_eq_chainSlotProduct C J length black start path test).trans ?_
  exact congrArg (fun mass : ℂ => (-1 : ℂ)^(∑ l, length l) *
    (∏ s : Σ l : Fin 4, Fin (length l),
      g (val (physicalT3ChainContractedSlot length black s true))
        (val (physicalT3ChainContractedSlot length black s false))) * mass *
    (∏ l, test l (value (physicalT3ChainReceivingSlot length black l)))) hp

/-- A native address carrying the prescribed grouped labels contributes
one orbit-normalized copy of the four signed Neumann products, with the
same original primitive and upper tests. The label equations are before
physical evaluation and therefore retain their meaning at coincident
coordinates. -/
theorem physicalT3_sectionNeumann_nativeWeight_of_groupedLabels
    [LinearOrder FieldOccurrence] {m n : ℕ}
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    (V : Finset Pt) (ix : Fin m ≃ JetLeg × V)
    (length : Fin 4 → ℕ) (horder : (∑ l, length l) = n)
    (start : Fin 4 → Fin m) (path : (l : Fin 4) → PhysicalT3NeumannChain (Fin m) (length l))
    (test : Fin 4 → Fin m → ℂ) (K : Finset FieldOccurrence → ℂ) (u z : ℂ)
    (edge : (Σ l : Fin 4, Fin (length l)) ≃ Fin n)
    (orb : PhysicalT3LabelledCorrectionOrbit length n)
    (a : GaussianOccurrenceFamily (Fin (n+1)) (n+n+4))
    (hlen : ∀ i, (a.words i).length = physicalT3ChainChildDegree orb.1 i+2)
    (F : PhysicalT3PlaneShellCutoff) (v : PhysicalT3ProductionVertex a [] (F.internal n))
    (e : Equiv.Perm (Fin (n+n+4))) (σ τ : Equiv.Perm (Fin n))
    (hB : ∀ i, e (Fin.castAdd 4 (Fin.castAdd n i)) = Fin.castAdd 4 (Fin.castAdd n (σ i)))
    (hW : ∀ i, e (Fin.castAdd 4 (Fin.natAdd n i)) = Fin.castAdd 4 (Fin.natAdd n (τ i)))
    (hE : ∀ i, e (Fin.natAdd (n+n) i) = Fin.natAdd (n+n) (v.2.1 i))
    (hpairs : List.map σ (contractionHistoryBlack v.2.2.2.2.val) =
      List.map τ (contractionHistoryWhite v.2.2.2.2.val))
    (mask : (i : Fin (n+1)) → (Fin (a.words i).length → JetLeg) → Prop) :
    let C := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix
    let J := vacuumPlanarSpatial_windowCompensator P V ix
    let color (i : Fin m) := decide ((ix i).1.1.val % 2 = 0)
    let black := color ∘ start
    let value := physicalT3ChainSlotValue length black start path
    let coord (i : Fin m) : JetLeg × Pt := ((ix i).1, (ix i).2.val)
    let val := coord ∘ value
    let full := val ∘ physicalT3ChainGroupedSlots black edge
    let ext (i : Fin 4) := full (Fin.natAdd (n+n) i)
    let upper := ∏ l, test l (value (physicalT3ChainReceivingSlot length black l))
    let g := (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)).value
    let R := coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel K O.shell.p)
    let Q := JetKernel.localize O.shell.p P.s0.val (coefficientRgCompensatingJet P.y)
    let U : SourceWord → Raw := fun _ m b x =>
      (if m = 4 then u * R m b x else 0) + (if m = 2 then z * Q.value m b x else 0)
    (∀ l j, color (path l j).1 = !black l ∧ color (path l j).2 = black l) →
    (∀ i j, e ((a.words i).get j) =
      physicalT3ChainChildOrder black edge orb ⟨i, Fin.cast (hlen i) j⟩) →
    v.2.2.1.val = (fun i : Fin (n+n) => full (e (Fin.castAdd 4 i))) →
    (∀ i, mask i (Prod.fst ∘ physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v i)) →
    upper * physicalT3ProductionVertexWeight mask g U (Prod.fst ∘ ext) (Prod.snd ∘ ext) v =
      (u * z^n) * (R 4 (Prod.fst ∘ coord ∘ start) (Prod.snd ∘ coord ∘ start) *
        (∏ l, physicalT3NeumannChainWeight C J (black l) (test l) (length l) (start l) (path l)) /
        (Fintype.card (PhysicalT3LabelledCorrectionOrbit length n) : ℂ)) := by
  intro C J color black value coord val full ext upper g R Q U hcol hword hz hm
  have hv : full ∘ (physicalT3ChainGroupedSlots black edge).symm = val := by
    funext j
    change val (physicalT3ChainGroupedSlots black edge
      ((physicalT3ChainGroupedSlots black edge).symm j)) = val j
    rw [Equiv.apply_symm_apply]
  have h := physicalT3_chainFibre_weight_of_groupedLabels length horder black edge orb a hlen F
    full g e σ τ v.2.1 hB hW hE hword v rfl hz hpairs mask K Q upper u z hm
  dsimp only at h
  rw [hv] at h
  have hprod := physicalT3_sectionNeumannWeight_eq_nativeChainProduct P O V ix length start path test hcol
  dsimp only at hprod
  change _ = (-1 : ℂ)^(∑ l, length l) * _ * _ * upper at hprod
  rw [horder] at hprod
  rw [h, hprod, physicalT3_labelledCorrectionOrbit_card length n horder]
  let L := ∏ s : Σ l : Fin 4, Fin (length l), g (val (physicalT3ChainContractedSlot length black s true))
    (val (physicalT3ChainContractedSlot length black s false))
  let M := ∏ s : Σ l : Fin 4, Fin (length l),
    Q.value 2 (Prod.fst ∘ fun j : Fin 2 => val (.inr (s, decide (j = 0))))
      (Prod.snd ∘ fun j : Fin 2 => val (.inr (s, decide (j = 0))))
  let A := R 4 (Prod.fst ∘ coord ∘ start) (Prod.snd ∘ coord ∘ start)
  change (u * z^n) * (((n+1).factorial : ℂ)⁻¹ *
      ((Nat.factorial 4 : ℂ) * (Nat.factorial 2 : ℂ)^n)⁻¹ *
      ((-1 : ℂ)^n * L) * A * M * upper) =
    (u * z^n) * (A * ((-1 : ℂ)^n * L * M * upper) /
      (((n+1).factorial * Nat.factorial 4 * (Nat.factorial 2)^n : ℕ) : ℂ))
  simp only [Nat.cast_mul, Nat.cast_pow, div_eq_mul_inv, mul_inv_rev]
  ring

end TiltedIsing.Impl.RG.Packet3
