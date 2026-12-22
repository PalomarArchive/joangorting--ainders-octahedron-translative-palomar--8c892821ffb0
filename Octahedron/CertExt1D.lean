module

public import Octahedron.BernsteinTree
public import Octahedron.CertExt1Grids

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

@[expose] public section

namespace Octahedron

private theorem ext1Grid_22_wf_b : checkGridWF 30 15 ext1Grid_22 = true := rfl
private theorem ext1Grid_22_chk : checkBernTreeSphere 30 BIAS1 ((.splitRad (.rot (.splitE0 (.rot (.rot (.splitE0 .leafNeg (.leafPruned (54, 29, 17) 100)))) .leafNeg)) (.leafPruned (46, 33, 21) 100))) (24, 12, 12) (32, 8, 8) (20, 20, 8) 48 3 4 ext1Grid_22 = true := rfl
theorem ext1Grid_22_neg : BoxNegSphere 30 15 BIAS1 (24, 12, 12) (32, 8, 8) (20, 20, 8) 48 3 4 ext1Grid_22 :=
  checkBernTreeSphere_sound 30 15 BIAS1 _ (24, 12, 12) (32, 8, 8) (20, 20, 8) 48 3 4 ext1Grid_22 (by omega) (by omega) (checkGridWF_sound 30 15 _ ext1Grid_22_wf_b) ext1Grid_22_chk

private theorem ext1Grid_34_wf_b : checkGridWF 30 15 ext1Grid_34 = true := rfl
private theorem ext1Grid_34_chk : checkBernTreeSphere 30 BIAS1 ((.rot (.splitE0 (.splitRad .leafNeg (.rot (.rot (.splitE0 .leafNeg .leafNeg)))) .leafNeg))) (18, 6, 0) (12, 12, 0) (16, 4, 4) 24 1 4 ext1Grid_34 = true := rfl
theorem ext1Grid_34_neg : BoxNegSphere 30 15 BIAS1 (18, 6, 0) (12, 12, 0) (16, 4, 4) 24 1 4 ext1Grid_34 :=
  checkBernTreeSphere_sound 30 15 BIAS1 _ (18, 6, 0) (12, 12, 0) (16, 4, 4) 24 1 4 ext1Grid_34 (by omega) (by omega) (checkGridWF_sound 30 15 _ ext1Grid_34_wf_b) ext1Grid_34_chk

theorem ext1Grid_9_wf_b : checkGridWF 30 15 ext1Grid_9 = true := rfl
theorem ext1Grid_9_eq : angSplitGridFast (rotGridNat 30 (rotGridNat 30 ext1Grid_9)) = (ext1Grid_11, ext1Grid_12) := rfl

theorem ext1Grid_14_wf_b : checkGridWF 30 15 ext1Grid_14 = true := rfl
theorem ext1Grid_14_eq : angSplitGridFast (rotGridNat 30 ext1Grid_14) = (ext1Grid_21, ext1Grid_22) := rfl

theorem ext1Grid_26_wf_b : checkGridWF 30 15 ext1Grid_26 = true := rfl
theorem ext1Grid_26_eq : angSplitGridFast (rotGridNat 30 ext1Grid_26) = (ext1Grid_33, ext1Grid_34) := rfl

private theorem ext1Grid_12_wf_b : checkGridWF 30 15 ext1Grid_12 = true := rfl
private theorem ext1Grid_12_chk : checkBernTreeSphere 30 BIAS1 ((.splitRad .leafNeg .leafNeg)) (28, 16, 4) (24, 24, 0) (20, 20, 8) 48 2 4 ext1Grid_12 = true := rfl
theorem ext1Grid_12_neg : BoxNegSphere 30 15 BIAS1 (28, 16, 4) (24, 24, 0) (20, 20, 8) 48 2 4 ext1Grid_12 :=
  checkBernTreeSphere_sound 30 15 BIAS1 _ (28, 16, 4) (24, 24, 0) (20, 20, 8) 48 2 4 ext1Grid_12 (by omega) (by omega) (checkGridWF_sound 30 15 _ ext1Grid_12_wf_b) ext1Grid_12_chk

private theorem ext1Grid_16_wf_b : checkGridWF 30 15 ext1Grid_16 = true := rfl
private theorem ext1Grid_16_chk : checkBernTreeSphere 30 BIAS1 ((.leafPruned (42, 42, 17) 100)) (12, 12, 0) (10, 10, 4) (16, 4, 4) 24 7 8 ext1Grid_16 = true := rfl
theorem ext1Grid_16_neg : BoxNegSphere 30 15 BIAS1 (12, 12, 0) (10, 10, 4) (16, 4, 4) 24 7 8 ext1Grid_16 :=
  checkBernTreeSphere_sound 30 15 BIAS1 _ (12, 12, 0) (10, 10, 4) (16, 4, 4) 24 7 8 ext1Grid_16 (by omega) (by omega) (checkGridWF_sound 30 15 _ ext1Grid_16_wf_b) ext1Grid_16_chk

theorem ext1Grid_1_wf_b : checkGridWF 30 15 ext1Grid_1 = true := rfl
theorem ext1Grid_1_eq : radSplitGridNat ext1Grid_1 = (ext1Grid_3, ext1Grid_4) := rfl

private theorem ext1Grid_28_wf_b : checkGridWF 30 15 ext1Grid_28 = true := rfl
private theorem ext1Grid_28_chk : checkBernTreeSphere 30 BIAS1 (.leafNeg) (18, 6, 0) (12, 12, 0) (16, 4, 4) 24 0 4 ext1Grid_28 = true := rfl
theorem ext1Grid_28_neg : BoxNegSphere 30 15 BIAS1 (18, 6, 0) (12, 12, 0) (16, 4, 4) 24 0 4 ext1Grid_28 :=
  checkBernTreeSphere_sound 30 15 BIAS1 _ (18, 6, 0) (12, 12, 0) (16, 4, 4) 24 0 4 ext1Grid_28 (by omega) (by omega) (checkGridWF_sound 30 15 _ ext1Grid_28_wf_b) ext1Grid_28_chk

end Octahedron
