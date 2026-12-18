-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalInterfaceFiber
public import TiltedIsing.Impl.Transfer.PhysicalInterfaceAreaBridge
public import TiltedIsing.Impl.Transfer.PhysicalInterfaceContact
public import TiltedIsing.Impl.Transfer.PhysicalSosLawNode
public import TiltedIsing.Impl.Transfer.PhysicalInterfaceVolumeTranslation
public import TiltedIsing.Impl.Transfer.PhysicalSosSorting
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Rooted physical-interface partition finiteness

The rooted interface sum is grouped by the third-stage SOS height as in
the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Transfer.SosSorting
open scoped Classical BigOperators ENNReal

/-- The rooted third-stage height as an atom of the frozen physical SOS carrier. -/
def physicalInterfaceRootThirdStageSos {n Θ₁ Θ₂ : ℕ+}
    (I : PhysicalInterfaceRoot n Θ₁ Θ₂) : PhysicalSosRoot n Θ₁ Θ₂ := by
  refine ⟨physicalInterfaceThirdStageHeight I.1, ?_⟩
  constructor
  · have hr := I.2
    rw [physicalInterfaceRootHeight_eq_thirdStage] at hr
    exact hr
  · exact physicalInterfaceThirdStageHeight_periodic I.1

/-- A rooted physical SOS height has a finite tilted-cylinder representative.
The cutoff is selected from the height's period cell and is not source data. -/
noncomputable def physicalSosRootCylinder {n Θ₁ Θ₂ : ℕ+}
    (S : PhysicalSosRoot n Θ₁ Θ₂) : SosCylinderHeight n Θ₁ Θ₂
      (Classical.choose (physicalSosSlab n Θ₁ Θ₂ S.1 (by
        change S.1 ∈ fGamma n Θ₁ Θ₂
        exact S.2.2))) := by
  let M := Classical.choose (physicalSosSlab n Θ₁ Θ₂ S.1 (by
    change S.1 ∈ fGamma n Θ₁ Θ₂
    exact S.2.2))
  have hcfg := Classical.choose_spec (physicalSosSlab n Θ₁ Θ₂ S.1 (by
    change S.1 ∈ fGamma n Θ₁ Θ₂
    exact S.2.2))
  have hgraph : IsGraphConfiguration (sosSpin S.1) := by
    intro x z
    have hheight : TiltedIsing.columnHeight (sosSpin S.1) x = S.1 x := by
      rw [← charge_column_eq_columnHeight]
      change charge (fun j : ℤ => decide (j < S.1 x)) = S.1 x
      exact charge_graphColumn _
    rw [hheight]
    rfl
  refine ⟨S.1, ?_, hgraph⟩
  have hspin : occupiedCubeConfiguration S.1 = sosSpin S.1 := rfl
  exact hspin ▸ hcfg

private theorem physicalInterface_thirdStageSpin_eq {n Θ₁ Θ₂ : ℕ+}
    (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) :
    tetris 2 I.1 = sosSpin (physicalInterfaceThirdStageHeight I) := by
  obtain ⟨K, hK, _⟩ := I.2
  have hends := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ K I.1 hK 2
  have hgraph := tetris_vertical_graph I.1 hends
  funext c
  rcases c with ⟨x,y,z⟩
  exact hgraph (x,y) z

/-- The interfaces whose third-stage height is one specified rooted SOS height. -/
abbrev PhysicalInterfaceThirdStageFiber {n Θ₁ Θ₂ : ℕ+}
    (S : PhysicalSosRoot n Θ₁ Θ₂) :=
  {I : PhysicalInterfaceRoot n Θ₁ Θ₂ // physicalInterfaceRootThirdStageSos I = S}

/-- A physical root in a fixed third-stage fiber is exactly an unbounded first-fiber
interface above the corresponding finite-slab SOS representative. -/
noncomputable def physicalInterfaceThirdStageFiberEquiv {n Θ₁ Θ₂ : ℕ+}
    (S : PhysicalSosRoot n Θ₁ Θ₂) :
    PhysicalInterfaceThirdStageFiber S ≃
      UnboundedInterfaceSosFiber (physicalSosRootCylinder S) where
  toFun I := ⟨I.1.1, by
    have hheight : physicalInterfaceThirdStageHeight I.1.1 = S.1 := by
      exact congrArg Subtype.val I.2
    change tetris 2 I.1.1 = sosSpin S.1
    exact (physicalInterface_thirdStageSpin_eq I.1.1).trans
      (congrArg sosSpin hheight)⟩
  invFun I := by
    have hheight : physicalInterfaceThirdStageHeight I.1 = S.1 := by
      have h := congrArg TiltedIsing.columnHeight I.2
      have hcolumn : TiltedIsing.columnHeight (sosSpin S.1) = S.1 := by
        funext x
        rw [← charge_column_eq_columnHeight]
        change charge (fun j : ℤ => decide (j < S.1 x)) = S.1 x
        exact charge_graphColumn _
      simpa [physicalSosRootCylinder, physicalInterfaceThirdStageHeight,
        hcolumn] using h
    refine ⟨⟨I.1, ?_⟩, ?_⟩
    · have hr := physicalInterfaceRootHeight_eq_thirdStage I.1
      rw [hr]
      change physicalInterfaceThirdStageHeight I.1 (0,0) = 0
      rw [hheight]
      exact S.2.1
    · apply Subtype.ext
      exact hheight
  left_inv I := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv I := by
    apply Subtype.ext
    rfl

/-- Disintegrate the actual rooted interface carrier over its rooted third-stage SOS height. -/
noncomputable def physicalInterfaceRootSosSigmaEquiv {n Θ₁ Θ₂ : ℕ+} :
    PhysicalInterfaceRoot n Θ₁ Θ₂ ≃
      Σ S : PhysicalSosRoot n Θ₁ Θ₂,
        UnboundedInterfaceSosFiber (physicalSosRootCylinder S) :=
  (Equiv.sigmaFiberEquiv physicalInterfaceRootThirdStageSos).symm.trans
    (Equiv.sigmaCongrRight physicalInterfaceThirdStageFiberEquiv)

/-- The graph excess above the monotone area is the SOS energy excess. -/
private theorem physicalSosRoot_areaExcess_eq_sosEnergy {n Θ₁ Θ₂ : ℕ+}
    (S : PhysicalSosRoot n Θ₁ Θ₂) :
    (TiltedIsing.isingEnergy n (sosSpin S.1) : ℝ) -
        (TiltedIsing.Impl.Lozenge.torusArea n Θ₁ Θ₂ : ℝ) =
      (TiltedIsing.sosEnergy n S.1 : ℝ) -
        ((n : ℕ) : ℝ) * (((Θ₁ : ℕ) : ℝ) + ((Θ₂ : ℕ) : ℝ)) := by
  have hspin : occupiedCubeConfiguration S.1 = sosSpin S.1 := rfl
  have hE := physicalGraph_isingEnergy n S.1
  rw [hspin] at hE
  have hEr : (TiltedIsing.isingEnergy n (sosSpin S.1) : ℝ) =
      ((n : ℕ) : ℝ)^2 + (TiltedIsing.sosEnergy n S.1 : ℝ) := by
    exact_mod_cast hE
  rw [hEr]
  simp [TiltedIsing.Impl.Lozenge.torusArea]
  ring

/-- The unperturbed rooted physical-interface weights are summable for all sufficiently large
inverse temperatures. This is the unweighted grouping step in the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
theorem physicalInterfaceRoot_unperturbed_summable :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ {n Θ₁ Θ₂ : ℕ+}, ∀ t : ℝ, t₀ ≤ t →
      Summable (fun I : PhysicalInterfaceRoot n Θ₁ Θ₂ =>
        Real.exp (-t * ((TiltedIsing.isingEnergy n I.1.1 : ℝ) -
          (TiltedIsing.Impl.Lozenge.torusArea n Θ₁ Θ₂ : ℝ)))) := by
  obtain ⟨tp, Cp, hCp, hpressure⟩ := unboundedInterfaceSosFiber_pressure
  obtain ⟨ts, hsos⟩ := unboundedInterfaceSosFiber_summable
  let t₀ := max (max tp ts) (Cp + 1)
  have ht₀ : 0 < t₀ := by
    dsimp [t₀]
    have hCp1 : 0 < Cp + 1 := by linarith [hCp]
    exact lt_of_lt_of_le hCp1 (le_max_right _ _)
  refine ⟨t₀, ht₀, ?_⟩
  intro n Θ₁ Θ₂ t ht
  have htP : tp ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
  have htS : ts ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
  have htc : Cp + 1 ≤ t := le_trans (le_max_right _ _) ht
  have htpos : 0 < t := lt_of_lt_of_le (by linarith [hCp]) htc
  have hexp : Real.exp (-t / 64) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    linarith
  let ε := Cp * Real.exp (-t / 64)
  have hε : ε ≤ Cp := by
    dsimp [ε]
    calc
      Cp * Real.exp (-t / 64) ≤ Cp * 1 := mul_le_mul_of_nonneg_left hexp hCp.le
      _ = Cp := by ring
  let r := t - ε
  have hr : 0 < r := by dsimp [r]; linarith
  have hbase : Summable (fun S : PhysicalSosRoot n Θ₁ Θ₂ =>
      Real.exp (-r * ((TiltedIsing.isingEnergy n (sosSpin S.1) : ℝ) -
        (TiltedIsing.Impl.Lozenge.torusArea n Θ₁ Θ₂ : ℝ)))) := by
    have hs := (TiltedIsing.sosBoltzmann_summable r hr n Θ₁ Θ₂).mul_left
      (Real.exp (r * (((n : ℕ) : ℝ) *
        (((Θ₁ : ℕ) : ℝ) + ((Θ₂ : ℕ) : ℝ)))))
    apply hs.congr
    intro S
    rw [physicalSosRoot_areaExcess_eq_sosEnergy]
    rw [← Real.exp_add]
    congr 1
    ring
  let E₀ : ℝ := TiltedIsing.Impl.Lozenge.torusArea n Θ₁ Θ₂
  let f : PhysicalInterfaceRoot n Θ₁ Θ₂ → ℝ := fun I =>
    Real.exp (-t * ((TiltedIsing.isingEnergy n I.1.1 : ℝ) - E₀))
  have hfiber (S : PhysicalSosRoot n Θ₁ Θ₂) :
      (∑' I : UnboundedInterfaceSosFiber (physicalSosRootCylinder S),
        ENNReal.ofReal (f ((physicalInterfaceRootSosSigmaEquiv
          (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)).symm ⟨S,I⟩))) ≤
        ENNReal.ofReal (Real.exp (ε * E₀)) *
          ENNReal.ofReal (Real.exp (-r *
            ((TiltedIsing.isingEnergy n (sosSpin S.1) : ℝ) - E₀))) := by
    let M := Classical.choose (physicalSosSlab n Θ₁ Θ₂ S.1 (by
      change S.1 ∈ fGamma n Θ₁ Θ₂
      exact S.2.2))
    let Sref := physicalSosRootCylinder S
    have hareaZ := interfaceFirstFiberArea_eq_graphIsingEnergy M Sref
    have harea :
        (sosInnerReferenceArea (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
          (interfaceFirstFiberReferenceHeight M Sref) : ℝ) =
          (TiltedIsing.isingEnergy n (sosSpin S.1) : ℝ) := by
      have hspin : occupiedCubeConfiguration S.1 = sosSpin S.1 := rfl
      have hareaInt :
          (sosInnerReferenceArea (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
            (interfaceFirstFiberReferenceHeight M Sref) : ℤ) =
            (TiltedIsing.isingEnergy n (sosSpin S.1) : ℤ) := by
        simpa [Sref, physicalSosRootCylinder, hspin] using hareaZ
      exact_mod_cast hareaInt
    have hpress := hpressure t n Θ₁ Θ₂ M Sref htP
    have hpressS :
        (∑' I : UnboundedInterfaceSosFiber Sref,
          ENNReal.ofReal (Real.exp (-t *
            ((TiltedIsing.isingEnergy n I.1.1 : ℝ) -
              (TiltedIsing.isingEnergy n (sosSpin S.1) : ℝ))))) ≤
          ENNReal.ofReal (Real.exp (Cp * Real.exp (-t / 64) *
            (sosInnerReferenceArea (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
              (interfaceFirstFiberReferenceHeight M Sref) : ℝ))) := by
      simpa [Sref, physicalSosRootCylinder] using hpress
    have hrootEnergy (I : UnboundedInterfaceSosFiber (physicalSosRootCylinder S)) :
        TiltedIsing.isingEnergy n
            ((physicalInterfaceRootSosSigmaEquiv
              (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)).symm ⟨S,I⟩).1.1 =
          TiltedIsing.isingEnergy n I.1.1 := by
      simp [physicalInterfaceRootSosSigmaEquiv, physicalInterfaceThirdStageFiberEquiv,
        Equiv.symm_trans, Equiv.sigmaCongrRight_symm]
    calc
      _ = ∑' I : UnboundedInterfaceSosFiber Sref,
          ENNReal.ofReal (Real.exp (-t *
            ((TiltedIsing.isingEnergy n (sosSpin S.1) : ℝ) - E₀))) *
          ENNReal.ofReal (Real.exp (-t *
            ((TiltedIsing.isingEnergy n I.1.1 : ℝ) -
              (TiltedIsing.isingEnergy n (sosSpin S.1) : ℝ)))) := by
          apply tsum_congr
          intro I
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
          congr 1
          rw [← Real.exp_add]
          congr 1
          dsimp [f]
          rw [hrootEnergy I]
          ring_nf
      _ = ENNReal.ofReal (Real.exp (-t *
            ((TiltedIsing.isingEnergy n (sosSpin S.1) : ℝ) - E₀))) *
          (∑' I : UnboundedInterfaceSosFiber Sref,
            ENNReal.ofReal (Real.exp (-t *
              ((TiltedIsing.isingEnergy n I.1.1 : ℝ) -
                (TiltedIsing.isingEnergy n (sosSpin S.1) : ℝ))))) :=
        ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (Real.exp (-t *
            ((TiltedIsing.isingEnergy n (sosSpin S.1) : ℝ) - E₀))) *
          ENNReal.ofReal (Real.exp (Cp * Real.exp (-t / 64) *
            (sosInnerReferenceArea (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
              (interfaceFirstFiberReferenceHeight M Sref) : ℝ))) := by
          exact mul_le_mul_of_nonneg_left hpressS (by positivity)
      _ = ENNReal.ofReal (Real.exp (ε * E₀)) *
          ENNReal.ofReal (Real.exp (-r *
            ((TiltedIsing.isingEnergy n (sosSpin S.1) : ℝ) - E₀))) := by
          rw [harea]
          simp_rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
          congr 1
          dsimp [ε, r]
          ring_nf
  have hsumBound :
      (∑' S : PhysicalSosRoot n Θ₁ Θ₂,
        ∑' I : UnboundedInterfaceSosFiber (physicalSosRootCylinder S),
          ENNReal.ofReal (f ((physicalInterfaceRootSosSigmaEquiv
            (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)).symm ⟨S,I⟩))) ≤
      ENNReal.ofReal (Real.exp (ε * E₀)) *
        ∑' S : PhysicalSosRoot n Θ₁ Θ₂,
          ENNReal.ofReal (Real.exp (-r *
            ((TiltedIsing.isingEnergy n (sosSpin S.1) : ℝ) - E₀))) := by
    calc
      _ ≤ ∑' S : PhysicalSosRoot n Θ₁ Θ₂,
          ENNReal.ofReal (Real.exp (ε * E₀)) *
            ENNReal.ofReal (Real.exp (-r *
              ((TiltedIsing.isingEnergy n (sosSpin S.1) : ℝ) - E₀))) :=
        ENNReal.tsum_le_tsum hfiber
      _ = _ := ENNReal.tsum_mul_left
  have hbaseENN :
      (∑' S : PhysicalSosRoot n Θ₁ Θ₂,
        ENNReal.ofReal (Real.exp (-r *
          ((TiltedIsing.isingEnergy n (sosSpin S.1) : ℝ) - E₀)))) ≠ ⊤ := by
    have hsum := ENNReal.ofReal_tsum_of_nonneg (fun S => Real.exp_nonneg _) hbase
    rw [← hsum]
    exact ENNReal.ofReal_ne_top
  have htotalENN :
      (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂, ENNReal.ofReal (f I)) ≠ ⊤ := by
    have heq :
        (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂, ENNReal.ofReal (f I)) =
          ∑' p : Σ S : PhysicalSosRoot n Θ₁ Θ₂,
              UnboundedInterfaceSosFiber (physicalSosRootCylinder S),
            ENNReal.ofReal (f ((physicalInterfaceRootSosSigmaEquiv
              (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)).symm p)) := by
      simpa using (physicalInterfaceRootSosSigmaEquiv
        (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)).tsum_eq
          (fun p => ENNReal.ofReal (f ((physicalInterfaceRootSosSigmaEquiv
            (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)).symm p)))
    rw [heq, ENNReal.tsum_sigma']
    have hconstant : ENNReal.ofReal (Real.exp (ε * E₀)) ≠ ⊤ :=
      ENNReal.ofReal_ne_top
    have hfinite := ENNReal.mul_ne_top hconstant hbaseENN
    exact ne_top_of_le_ne_top hfinite hsumBound
  have hnorm : (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂, ‖f I‖ₑ) ≠ ⊤ := by
    simpa [Real.enorm_eq_ofReal_abs, f] using htotalENN
  have hsummable := (tsum_enorm_ne_top_iff_summable_norm.mp hnorm).of_norm
  simpa [f, E₀] using hsummable

/-- The actual contact-perturbed rooted partition is finite for all sufficiently large
inverse temperatures, the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
theorem physicalInterfaceLaw_rootedFiniteness {C₀ : ℕ}
    (U : TiltedIsing.Impl.Interface.InterfacePerturbation C₀)
    : ∃ β₀ : ℝ, ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
      (M : TiltedIsing.Impl.Lozenge.TorusTiling n Θ₁ Θ₂)
      (hM : M ∈ TiltedIsing.Impl.Lozenge.gammaCompatible n Θ₁ Θ₂),
      ∀ β : ℝ, β₀ ≤ β →
      (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
        TiltedIsing.Impl.Interface.interfacePerturbedWeight U β hn M hM I.1) ≠ ⊤ := by
  obtain ⟨t₀, ht₀, hUnperturbed⟩ :=
    physicalInterfaceRoot_unperturbed_summable
  let β₀ := max U.threshold (max 0 (t₀ + U.normC))
  refine ⟨β₀, ?_⟩
  intro n Θ₁ Θ₂ hn M hM β hβ₀
  have hβThreshold : U.threshold ≤ β := le_trans (le_max_left _ _) hβ₀
  have hβnonneg : 0 ≤ β := by
    calc
      0 ≤ max 0 (t₀ + U.normC) := le_max_left _ _
      _ ≤ β₀ := le_max_right _ _
      _ ≤ β := hβ₀
  have ht₀plus : t₀ + U.normC ≤ β := by
    calc
      t₀ + U.normC ≤ max 0 (t₀ + U.normC) := le_max_right _ _
      _ ≤ β₀ := le_max_right _ _
      _ ≤ β := hβ₀
  let δ := U.normC * Real.exp (-U.normc * β)
  let t := β - δ
  have hexp : Real.exp (-U.normc * β) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have hprod : 0 ≤ U.normc * β := mul_nonneg U.normc_pos.le hβnonneg
    linarith
  have hδ : δ ≤ U.normC := by
    dsimp [δ]
    calc
      U.normC * Real.exp (-U.normc * β) ≤ U.normC * 1 :=
        mul_le_mul_of_nonneg_left hexp U.normC_pos.le
      _ = U.normC := by ring
  have ht₀t : t₀ ≤ t := by
    dsimp [t]
    linarith
  have hrealSummable := hUnperturbed (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) t ht₀t
  have hbaseENN :
      (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
        ENNReal.ofReal (Real.exp (-t *
          ((TiltedIsing.isingEnergy n I.1.1 : ℝ) -
            (TiltedIsing.Impl.Lozenge.torusArea n Θ₁ Θ₂ : ℝ))))) ≠ ⊤ := by
    have hsum := ENNReal.ofReal_tsum_of_nonneg
      (fun I => Real.exp_nonneg _) hrealSummable
    rw [← hsum]
    exact ENNReal.ofReal_ne_top
  have hpoint (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
      TiltedIsing.Impl.Interface.interfacePerturbedWeight U β hn M hM I.1 ≤
        ENNReal.ofReal (Real.exp (δ *
          (TiltedIsing.Impl.Lozenge.torusArea n Θ₁ Θ₂ : ℝ))) *
        ENNReal.ofReal (Real.exp (-t *
          ((TiltedIsing.isingEnergy n I.1.1 : ℝ) -
            (TiltedIsing.Impl.Lozenge.torusArea n Θ₁ Θ₂ : ℝ)))) := by
    simpa [δ, t] using
      physicalInterfacePerturbedWeight_le U β hβThreshold hn M hM I.1
  have htotalBound :
      (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
        TiltedIsing.Impl.Interface.interfacePerturbedWeight U β hn M hM I.1) ≤
        ENNReal.ofReal (Real.exp (δ *
          (TiltedIsing.Impl.Lozenge.torusArea n Θ₁ Θ₂ : ℝ))) *
          (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
            ENNReal.ofReal (Real.exp (-t *
              ((TiltedIsing.isingEnergy n I.1.1 : ℝ) -
                (TiltedIsing.Impl.Lozenge.torusArea n Θ₁ Θ₂ : ℝ))))) := by
    calc
      _ ≤ ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
          ENNReal.ofReal (Real.exp (δ *
            (TiltedIsing.Impl.Lozenge.torusArea n Θ₁ Θ₂ : ℝ))) *
            ENNReal.ofReal (Real.exp (-t *
              ((TiltedIsing.isingEnergy n I.1.1 : ℝ) -
                (TiltedIsing.Impl.Lozenge.torusArea n Θ₁ Θ₂ : ℝ)))) :=
        ENNReal.tsum_le_tsum hpoint
      _ = _ := ENNReal.tsum_mul_left
  have hconstant : ENNReal.ofReal (Real.exp (δ *
      (TiltedIsing.Impl.Lozenge.torusArea n Θ₁ Θ₂ : ℝ))) ≠ ⊤ :=
    ENNReal.ofReal_ne_top
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hconstant hbaseENN) htotalBound

/-! **Statement — `prop:physical-interface-law#rooted-finiteness`**
(the proof of Proposition 6.19 [`prop:physical-interface-law`]).

Verbatim Lean statement:

```lean
theorem physicalInterfaceLaw_rootedFiniteness {C₀ : ℕ}
    (U : TiltedIsing.Impl.Interface.InterfacePerturbation C₀)
    : ∃ β₀ : ℝ, ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
      (M : TiltedIsing.Impl.Lozenge.TorusTiling n Θ₁ Θ₂)
      (hM : M ∈ TiltedIsing.Impl.Lozenge.gammaCompatible n Θ₁ Θ₂),
      ∀ β : ℝ, β₀ ≤ β →
      (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
        TiltedIsing.Impl.Interface.interfacePerturbedWeight U β hn M hM I.1) ≠ ⊤
```

* Admissible perturbation: `U` is the only perturbation parameter.
* Uniform torus and matching data: `∀ {n Θ₁ Θ₂} hn M hM` follows the existential threshold,
  so `β₀` depends only on `U`, as required by the source's uniform large-β statement.
* Fixed physical torus: `n Θ₁ Θ₂` are the tilted periods and `hn` supplies the lower-period
  condition used by the physical contact carrier.
* Prescribed matching sector: `M` and `hM` select the source sector.
* Sufficiently large inverse temperature: `∀ β, β₀ ≤ β` follows all torus data.
* Rooted finite partition: the ENNReal sum over `PhysicalInterfaceRoot` is not top.
-/

end TiltedIsing.Impl.Transfer
end
