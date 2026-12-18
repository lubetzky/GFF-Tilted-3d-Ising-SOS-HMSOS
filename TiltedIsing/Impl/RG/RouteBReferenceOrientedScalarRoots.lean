-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceOrientedReceiving
public import TiltedIsing.Impl.RG.RouteBReferenceVacuumDatum
public import TiltedIsing.Impl.RG.SelectedReceiverBridge

/-! # Regrouping the oriented scalar multiplier by vacuum shapes -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Height Packet3 PlaneContract MeasureTheory
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open scoped BigOperators

/-- The plane contact in canonical field order carries the negative of
the auxiliary contact in Item 5 order, divided by the plane source scale.
This identifies the local receiving atom for an interacting coupling. -/
theorem routeBOrientedTaylorRun_receiverContact_eq_auxiliary
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (W : RouteBReferenceOrders) (hfin) (j : ℕ) (e : CoefficientRgEdge) (i : Fin 2) :
    let D := physicalNativeShellChart A
    let Q := routeBPhaseZeroTaylorRun_negatedContacts A b g c W hfin
    let cPlane (r : Fin 3) (χ : Bool) :=
      c r (referenceLatticeOrientedFlavor D (if χ then 0 else 1))
    let χ := decide (referenceLatticeOrientedFlavor D i = 0)
    nativeDivisor D g j ≠ 0 →
    receiverContact D g cPlane j 2 1
        (fun l => (nativePositionLocalPairColors χ l, JetMultiIndex.zero)) (fun _ => e.2) =
      VectorMeasure.dirac 0
        (-Q.source j e i i /
          (((packet7InitialRadius D / 2) * (packet7C3Parameters D).sqrtDisc : ℝ) : ℂ)) := by
  classical
  intro D Q cPlane χ hdiv
  let ω := referenceLatticeOrientedFlavor D i
  have hcol : cPlane e.2 χ = c e.2 i := by
    have hidx : (if χ then (0 : Fin 2) else 1) = ω := by
      change (if decide (ω = 0) then (0 : Fin 2) else 1) = ω
      by_cases h : ω = 0
      · simp [h]
      · have h₁ : ω = 1 := by omega
        simp [h₁]
    change c e.2 (referenceLatticeOrientedFlavor D (if χ then 0 else 1)) = _
    rw [hidx, referenceLatticeOrientedFlavor_involutive]
  rw [receiverContact_markedPair_atoms]
  have hNative (η : Bool) :
      nativePositionPrescribedMarkedContacts D g (if η then 1 else -1) j
        (nativePositionLocalPairColors χ) =
      if η = χ then
        nativeDivisor D g j * packet7C3ComplexOutgoingDensity D g j (if η then 1 else -1) /
          (((packet7InitialRadius D / 2) * (packet7C3Parameters D).sqrtDisc : ℝ) : ℂ)
      else 0 := by
    have hneg : (-1 : ℤˣ) ≠ 1 := by decide
    cases η <;> cases χ <;>
      simp [nativePositionPrescribedMarkedContacts, hneg] <;>
      (intro h
       first
       | exact (h rfl).elim
       | have hn := congrFun h (0 : Fin 2)
         simp [nativePositionLocalPairColors] at hn)
  simp only [hNative, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hcol]
  have hω : (if χ then (1 : ℤˣ) else -1) = packet7C3Chirality ω := by
    by_cases h : ω = 0 <;> simp [χ, ω, packet7C3Chirality, h]
  rw [hω]
  congr 1
  change c e.2 i / packet9InitialDensity D g (packet7C3Chirality ω) *
      (nativeDivisor D g j)⁻¹ *
      (nativeDivisor D g j * packet7C3ComplexOutgoingDensity D g j (packet7C3Chirality ω) / _) =
    -(-(if i = i then c e.2 i * packet7C3Density D g j (packet7C3Chirality ω) else 0)) / _
  simp only [ite_true, neg_neg, packet9InitialDensity, packet7C3ComplexOutgoingDensity_real,
    packet7C3Density, div_eq_mul_inv]
  simp only [mul_assoc]
  rw [← mul_assoc (nativeDivisor D g j)⁻¹ (nativeDivisor D g j), inv_mul_cancel₀ hdiv, one_mul]
  ring

/-- Regroup the auxiliary polarized contractions by the actual vacuum
datum and ordered owner assignment of each plane shape. A joint mass in
the displacement and shape variables justifies taking the Fourier test
after this regrouping. -/
theorem routeBOrientedTaylorRun_scalarShape_hasSum_of_polarized_fibres
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (W : RouteBReferenceOrders) (hfin) (v : ℂ) (j : ℕ) (i t : Fin 3)
    (k : ℝ × ℝ) (L : (ℤ × ℤ) → SelectedP180ScalarShape → ℂ)
    (hMass : Summable fun x : (ℤ × ℤ) × SelectedP180ScalarShape => ‖L x.1 x.2‖) :
    let Q := routeBPhaseZeroTaylorRun_negatedContacts A b g c W hfin
    let B (w : SourceWord) : Raw := fun n a x =>
      (w.length.factorial : ℂ) * Q.toPrimitive.sourcePrepared j w n a x
    let root (d : SelectedP180ScalarShape) :
        Σ r : ℕ, SourceRGVacuumColorDatum (r+1) × (Fin 2 → Fin (r+1)) :=
      ⟨d.r, routeBVacuumDatum d, fun l => (d.sourceSlots l).1⟩
    (∀ z r (d : SourceRGVacuumColorDatum (r+1)) (owner : Fin 2 → Fin (r+1)),
      HasSum (fun s : {s // root s = ⟨r, d, owner⟩} => L z s.1)
        (v * (((r+1).factorial : ℂ)⁻¹ *
          sourceRGVacuumContraction (Q.toPrimitive.paired j) (r+1) d
            (fun l => B (subword [(0, i), (-z, t)] owner l))))) →
    HasSum (fun s => ∑' z, heightTestPhase (packet8ReflInv k) (-z) * L z s)
      (p180Item5Plane v (routeBOrientedTaylorRun A b g c W hfin) j i t k) := by
  classical
  intro Q B root hfibre
  let phased (x : (ℤ × ℤ) × SelectedP180ScalarShape) :=
    heightTestPhase (packet8ReflInv k) (-x.1) * L x.1 x.2
  have hphased : Summable (fun x => ‖phased x‖) := by
    simpa only [phased, norm_mul, norm_heightTestPhase, one_mul] using hMass
  have hSumZ (z : ℤ × ℤ) :
      HasSum (L z) (p180Item5Kernel v (routeBOrientedTaylorRun A b g c W hfin) j i t z) := by
    let e : SourceWord := [(0, i), (-z, t)]
    let F (r : ℕ) (d : SourceRGVacuumColorDatum (r+1)) (owner : Fin 2 → Fin (r+1)) :=
      v * (((r+1).factorial : ℂ)⁻¹ * sourceRGVacuumContraction (Q.toPrimitive.paired j)
        (r+1) d (fun l => B (subword e owner l)))
    let u := ∑' s, L z s
    have hGrouped := ((hMass.prod_factor z).of_norm.hasSum.tsum_fiberwise root)
    have hRoot : HasSum (fun a : Σ r : ℕ,
        SourceRGVacuumColorDatum (r+1) × (Fin 2 → Fin (r+1)) => F a.1 a.2.1 a.2.2) u :=
      hGrouped.congr_fun (fun ⟨r, d, owner⟩ => (hfibre z r d owner).tsum_eq.symm)
    have hArity := hRoot.sigma (fun r => (hRoot.summable.sigma_factor r).hasSum)
    have hk := routeBOrientedTaylorRun_item5Kernel_eq_polarized_contractions A b g c W hfin
      v j i t z
    have he : List.ofFn (![(0, i), (-z, t)] : Fin 2 → CoefficientRgEdge) = e := by
      simp [e, List.ofFn_succ]
    change p180Item5Kernel v (routeBOrientedTaylorRun A b g c W hfin) j i t z = v *
      (∑' r : ℕ, ∑' d : SourceRGVacuumColorDatum (r+1), ((r+1).factorial : ℂ)⁻¹ *
        ∑ owner : Fin (List.ofFn (![(0, i), (-z, t)] : Fin 2 → CoefficientRgEdge)).length → Fin (r+1),
          sourceRGVacuumContraction (Q.toPrimitive.paired j) (r+1) d
            (fun l => B (subword (List.ofFn (![(0, i), (-z, t)] : Fin 2 → CoefficientRgEdge)) owner l)))
      at hk
    rw [he] at hk
    have hInner (r : ℕ) : (∑' a : SourceRGVacuumColorDatum (r+1) × (Fin 2 → Fin (r+1)), F r a.1 a.2) =
        v * (∑' d : SourceRGVacuumColorDatum (r+1), ((r+1).factorial : ℂ)⁻¹ *
          ∑ owner : Fin 2 → Fin (r+1), sourceRGVacuumContraction (Q.toPrimitive.paired j)
            (r+1) d (fun l => B (subword e owner l))) := by
      rw [(hRoot.summable.sigma_factor r).tsum_prod, ← tsum_mul_left]
      apply tsum_congr
      intro d
      simp only [F, tsum_fintype, Finset.mul_sum]
    have hu := hArity.tsum_eq
    simp only [hInner] at hu
    rw [tsum_mul_left] at hu
    have hResult : p180Item5Kernel v (routeBOrientedTaylorRun A b g c W hfin) j i t z = u :=
      hk.trans hu
    rw [hResult]
    exact (hMass.prod_factor z).of_norm.hasSum
  have hRead := hphased.of_norm.hasSum.prod_fiberwise fun z =>
    (hSumZ z).mul_left (heightTestPhase (packet8ReflInv k) (-z))
  have hSwap := (Equiv.prodComm SelectedP180ScalarShape (ℤ × ℤ)).hasSum_iff.mpr
    hphased.of_norm.hasSum
  have hShape := hSwap.prod_fiberwise fun s =>
    (hSwap.summable.prod_factor s).hasSum
  have heq : (∑' x, phased x) =
      p180Item5Plane v (routeBOrientedTaylorRun A b g c W hfin) j i t k := by
    rw [← hRead.tsum_eq]
    rfl
  rw [← heq]
  exact hShape

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
