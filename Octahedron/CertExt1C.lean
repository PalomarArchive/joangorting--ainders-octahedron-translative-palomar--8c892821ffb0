module

public import Octahedron.BernsteinTree
public import Octahedron.CertExt1Grids

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

@[expose] public section

namespace Octahedron

private theorem ext1Grid_11_wf_b : checkGridWF 30 15 ext1Grid_11 = true := rfl
private theorem ext1Grid_11_chk : checkBernTreeSphere 30 BIAS1 ((.rot (.rot (.splitE0 (.splitRad .leafNeg (.rot (.splitE0 .leafNeg .leafNeg))) .leafNeg)))) (32, 8, 8) (28, 16, 4) (20, 20, 8) 48 2 4 ext1Grid_11 = true := rfl
theorem ext1Grid_11_neg : BoxNegSphere 30 15 BIAS1 (32, 8, 8) (28, 16, 4) (20, 20, 8) 48 2 4 ext1Grid_11 :=
  checkBernTreeSphere_sound 30 15 BIAS1 _ (32, 8, 8) (28, 16, 4) (20, 20, 8) 48 2 4 ext1Grid_11 (by omega) (by omega) (checkGridWF_sound 30 15 _ ext1Grid_11_wf_b) ext1Grid_11_chk

private theorem ext1Grid_33_wf_b : checkGridWF 30 15 ext1Grid_33 = true := rfl
private theorem ext1Grid_33_chk : checkBernTreeSphere 30 BIAS1 ((.rot (.rot (.splitE0 .leafNeg (.splitRad (.rot (.splitE0 (.leafPruned (83, 8, 8) 100) .leafNeg)) (.leafPruned (75, 25, 0) 100)))))) (24, 0, 0) (18, 6, 0) (16, 4, 4) 24 1 4 ext1Grid_33 = true := rfl
theorem ext1Grid_33_neg : BoxNegSphere 30 15 BIAS1 (24, 0, 0) (18, 6, 0) (16, 4, 4) 24 1 4 ext1Grid_33 :=
  checkBernTreeSphere_sound 30 15 BIAS1 _ (24, 0, 0) (18, 6, 0) (16, 4, 4) 24 1 4 ext1Grid_33 (by omega) (by omega) (checkGridWF_sound 30 15 _ ext1Grid_33_wf_b) ext1Grid_33_chk

theorem ext1Grid_3_wf_b : checkGridWF 30 15 ext1Grid_3 = true := rfl
theorem ext1Grid_3_eq : angSplitGridFast (rotGridNat 30 (rotGridNat 30 ext1Grid_3)) = (ext1Grid_5, ext1Grid_6) := rfl

theorem ext1Grid_17_wf_b : checkGridWF 30 15 ext1Grid_17 = true := rfl
theorem ext1Grid_17_eq : angSplitGridFast (rotGridNat 30 ext1Grid_17) = (ext1Grid_19, ext1Grid_20) := rfl

theorem ext1Grid_25_wf_b : checkGridWF 30 15 ext1Grid_25 = true := rfl
theorem ext1Grid_25_eq : angSplitGridFast (rotGridNat 30 ext1Grid_25) = (ext1Grid_27, ext1Grid_28) := rfl

private theorem ext1Grid_6_wf_b : checkGridWF 30 15 ext1Grid_6 = true := rfl
private theorem ext1Grid_6_chk : checkBernTreeSphere 30 BIAS1 (.leafNeg) (10, 10, 4) (8, 8, 8) (16, 4, 4) 24 0 2 ext1Grid_6 = true := rfl
theorem ext1Grid_6_neg : BoxNegSphere 30 15 BIAS1 (10, 10, 4) (8, 8, 8) (16, 4, 4) 24 0 2 ext1Grid_6 :=
  checkBernTreeSphere_sound 30 15 BIAS1 _ (10, 10, 4) (8, 8, 8) (16, 4, 4) 24 0 2 ext1Grid_6 (by omega) (by omega) (checkGridWF_sound 30 15 _ ext1Grid_6_wf_b) ext1Grid_6_chk

theorem ext1Grid_15_wf_b : checkGridWF 30 15 ext1Grid_15 = true := rfl
theorem ext1Grid_15_eq : radSplitGridNat ext1Grid_15 = (ext1Grid_17, ext1Grid_18) := rfl

theorem ext1Grid_4_wf_b : checkGridWF 30 15 ext1Grid_4 = true := rfl
theorem ext1Grid_4_eq : radSplitGridNat ext1Grid_4 = (ext1Grid_7, ext1Grid_8) := rfl

theorem ext1Grid_27_wf_b : checkGridWF 30 15 ext1Grid_27 = true := rfl
theorem ext1Grid_27_eq : radSplitGridNat ext1Grid_27 = (ext1Grid_29, ext1Grid_30) := rfl

theorem ext1Grid_2_wf_b : checkGridWF 30 15 ext1Grid_2 = true := rfl
theorem ext1Grid_2_eq : radSplitGridNat ext1Grid_2 = (ext1Grid_23, ext1Grid_24) := rfl

end Octahedron
