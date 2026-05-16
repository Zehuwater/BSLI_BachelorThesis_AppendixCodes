(* ::Package:: *)

(* ================================================================ *)
(*               de Sitter\:65f6\:7a7a\:4e2d\:7684\:6df7\:5408\:4f20\:64ad\:5b50                           *)
(*               \:5185\:90e8\:65f6\:95f4\:5bfc\:6570\:7248\:672c       partial_{tau'} G(tau', tau)   *)
(*          \:6700\:7ec8\:7ed3\:6784:                                                *)
(*    G_\[PlusMinus](z) = i lambda2 pref [                                     *)
(*                HankelH1[nu,z] A_\[PlusMinus](z)                             *)
(*              + HankelH2[Conjugate[nu],z] B_\[PlusMinus](z)                  *)
(*             ]                                                    *)
(*                                                                  *)
(*  with z = -k tau, zp = -k taup.                                  *)
(* ================================================================ *)


(* 0. \:6e05\:7a7a\:73af\:5883\:548c\:5168\:6587\:5047\:8bbe                                              *)
ClearAll["Global`*"];
$Assumptions = {
   H > 0, k > 0, lambda2 > 0,
   z > 0, zp > 0,
   tau < 0, taup < 0,
   eps > 0,
   Element[nu, Complexes]
};


(* 1. \:6a21\:51fd\:6570                                               *)
u[t_] := H/Sqrt[2 k^3]*(1 + I k t)*Exp[-I k t];
uc[t_] := H/Sqrt[2 k^3]*(1 - I k t)*Exp[I k t];


(* 2.                      \:65e0\:8d28\:91cf\:4f20\:64ad\:5b50                              *)
GGreater[t1_, t2_] := u[t1]*uc[t2];
GLess[t1_, t2_] := uc[t1]*u[t2];


(* 3.                \:6709\:8d28\:91cf\:7684\:4f20\:64ad\:5b50                                  *)
DGreater[t1_, t2_] := (
   (Pi/4)*Exp[-Pi*Im[nu]]*H^2*
    (-t1)^(3/2)*(-t2)^(3/2)*
    HankelH1[nu, -k*t1]*
    HankelH2[Conjugate[nu], -k*t2]
);
DLess[t1_, t2_] := (
   (Pi/4)*Exp[-Pi*Im[nu]]*H^2*
    (-t1)^(3/2)*(-t2)^(3/2)*
    HankelH2[Conjugate[nu], -k*t1]*
    HankelH1[nu, -k*t2]
);


(* 4. \:65e0\:8d28\:91cf\:4f20\:64ad\:5b50\:7684\:5185\:90e8\:65f6\:95f4\:5bfc\:6570\:ff0c\:5bfc\:6570\:76f8\:5bf9\:4e8e\:79ef\:5206\:4e3a\:65f6\:95f4taup  *)
dTaupGGreater[t1_, t2_] := FullSimplify[
   D[GGreater[t1, t2], t1],
   Assumptions -> $Assumptions
];
dTaupGLess[t1_, t2_] := FullSimplify[
   D[GLess[t1, t2], t1],
   Assumptions -> $Assumptions
];


(* 5. Schwinger-Keldysh \:6838\:51fd\:6570  G_+                 *)
tauKernelSeg1Plus = FullSimplify[
   (
     DGreater[tau, taup]*dTaupGGreater[taup, tau]
      - DLess[tau, taup]*dTaupGLess[taup, tau]
   )/((-H*taup)^3),
   Assumptions -> $Assumptions
];
tauKernelSeg2Plus = FullSimplify[
   DLess[tau, taup]*
    (dTaupGGreater[taup, tau] - dTaupGLess[taup, tau])/
    ((-H*taup)^3),
   Assumptions -> $Assumptions
];


(* 6. \:91cd\:65b0\:5b9a\:4e49\:53d8\:91cf: z = -k tau, zp = -k taup                     *)
toZRules = {tau -> -z/k, taup -> -zp/k};
zKernelSeg1Plus = FullSimplify[
   (tauKernelSeg1Plus /. toZRules)*(-1/k),
   Assumptions -> $Assumptions
];
zKernelSeg2Plus = FullSimplify[
   (tauKernelSeg2Plus /. toZRules)*(-1/k),
   Assumptions -> $Assumptions
];


(* 7.\:63d0\:53d6\:5171\:540c\:56e0\:5b50                                            *)
prefactor = (Pi*H)/(8*k^3)*Exp[-Pi*Im[nu]]*z^(3/2);
reducedKernelSeg1Plus = FullSimplify[
   zKernelSeg1Plus/prefactor,
   Assumptions -> $Assumptions
];
reducedKernelSeg2Plus = FullSimplify[
   zKernelSeg2Plus/prefactor,
   Assumptions -> $Assumptions
];


(* 8.  A/B \:5206\:89e3 (G_+)                             *)
(* reducedKernelSeg1Plus = H1(z) A1Plus + H2(z) B1Plus              *)
(* reducedKernelSeg2Plus = H1(z) A2Plus + H2(z) B2Plus              *)
A1Plus[z_, zp_] := (
   (1 + I*z)*Exp[-I*z]*Exp[I*zp]*
    HankelH2[Conjugate[nu], zp]/Sqrt[zp]
);
A2Plus[z_, zp_] := 0;
B1Plus[z_, zp_] := (
   (I*z - 1)*Exp[I*z]*Exp[-I*zp]*
    HankelH1[nu, zp]/Sqrt[zp]
);
B2Plus[z_, zp_] := (
   (
     (I*z - 1)*Exp[I*z]*Exp[-I*zp]
      + (1 + I*z)*Exp[-I*z]*Exp[I*zp]
   )*
    HankelH1[nu, zp]/Sqrt[zp]
);
reducedKernelSeg1PlusAB = FullSimplify[
   HankelH1[nu, z]*A1Plus[z, zp]
    + HankelH2[Conjugate[nu], z]*B1Plus[z, zp],
   Assumptions -> $Assumptions
];
reducedKernelSeg2PlusAB = FullSimplify[
   HankelH1[nu, z]*A2Plus[z, zp]
    + HankelH2[Conjugate[nu], z]*B2Plus[z, zp],
   Assumptions -> $Assumptions
];
checkPlusSeg1 = FullSimplify[
   reducedKernelSeg1Plus - reducedKernelSeg1PlusAB,
   Assumptions -> $Assumptions
];
checkPlusSeg2 = FullSimplify[
   reducedKernelSeg2Plus - reducedKernelSeg2PlusAB,
   Assumptions -> $Assumptions
];


(* 9. A_+(z), B_+(z)                                                *)
(* \:7b49\:4ef7\:4e8e:int_z^inf = int_0^inf - int_0^z, with the i epsilon regulator. *)
APlus[z_] := HoldForm[
   (1 + I*z)*Exp[-I*z]*
    (
      Integrate[
       HankelH2[Conjugate[nu], zp]*Exp[(I - eps)*zp]/Sqrt[zp],
       {zp, 0, Infinity},
       GenerateConditions -> False]
      - Integrate[
       HankelH2[Conjugate[nu], zp]*Exp[I*zp]/Sqrt[zp],
       {zp, 0, z},
       GenerateConditions -> False]
    )
];
BPlus[z_] := HoldForm[
   (I*z - 1)*Exp[I*z]*
    (
      Integrate[
       HankelH1[nu, zp]*Exp[-I*(1 - I*eps)*zp]/Sqrt[zp],
       {zp, 0, Infinity},
       GenerateConditions -> False]
      - 2*Integrate[
       HankelH1[nu, zp]*Exp[-I*zp]/Sqrt[zp],
       {zp, 0, z},
       GenerateConditions -> False]
    )
    - (1 + I*z)*Exp[-I*z]*
     Integrate[
      HankelH1[nu, zp]*Exp[I*zp]/Sqrt[zp],
      {zp, 0, z},
      GenerateConditions -> False]
];


(* 10. \[OpenCurlyDoubleQuote]+\[CloseCurlyDoubleQuote]\:79ef\:5206 A_+(z), B_+(z)                       *)
APlusSegment[z_] := HoldForm[
   Integrate[A1Plus[z, zp], {zp, z, Infinity},
     GenerateConditions -> False]
    - Integrate[A2Plus[z, zp], {zp, 0, z},
     GenerateConditions -> False]
];
BPlusSegment[z_] := HoldForm[
   Integrate[B1Plus[z, zp], {zp, z, Infinity},
     GenerateConditions -> False]
    - Integrate[B2Plus[z, zp], {zp, 0, z},
     GenerateConditions -> False]
];


(* 11. \:6700\:7ec8 G_+(z)                                                  *)
GmixPlus[z_] := HoldForm[
   I*lambda2*prefactor*
    (
      HankelH1[nu, z]*APlus[z]
       + HankelH2[Conjugate[nu], z]*BPlus[z]
    )
];


(* 12.  A/B \:5206\:89e3 (G_-)                          *)
A1Minus[z_, zp_] := (
   (1 + I*z)*Exp[-I*z]*Exp[I*zp]*
    HankelH2[Conjugate[nu], zp]/Sqrt[zp]
);
A2Minus[z_, zp_] := (
   (
     (1 + I*z)*Exp[-I*z]*Exp[I*zp]
      + (I*z - 1)*Exp[I*z]*Exp[-I*zp]
   )*
    HankelH2[Conjugate[nu], zp]/Sqrt[zp]
);
B1Minus[z_, zp_] := (
   (I*z - 1)*Exp[I*z]*Exp[-I*zp]*
    HankelH1[nu, zp]/Sqrt[zp]
);
B2Minus[z_, zp_] := 0;


(* 13. A_-(z), B_-(z)                                                *)
AMinus[z_] := HoldForm[
   (1 + I*z)*Exp[-I*z]*
    (
      Integrate[
       HankelH2[Conjugate[nu], zp]*Exp[(I - eps)*zp]/Sqrt[zp],
       {zp, 0, Infinity},
       GenerateConditions -> False]
      - 2*Integrate[
       HankelH2[Conjugate[nu], zp]*Exp[I*zp]/Sqrt[zp],
       {zp, 0, z},
       GenerateConditions -> False]
    )
    - (I*z - 1)*Exp[I*z]*
     Integrate[
      HankelH2[Conjugate[nu], zp]*Exp[-I*zp]/Sqrt[zp],
      {zp, 0, z},
      GenerateConditions -> False]
];
BMinus[z_] := HoldForm[
   (I*z - 1)*Exp[I*z]*
    (
      Integrate[
       HankelH1[nu, zp]*Exp[-I*(1 - I*eps)*zp]/Sqrt[zp],
       {zp, 0, Infinity},
       GenerateConditions -> False]
      - Integrate[
       HankelH1[nu, zp]*Exp[-I*zp]/Sqrt[zp],
       {zp, 0, z},
       GenerateConditions -> False]
    )
];


(* 14. -\:79ef\:5206 A_-(z), B_-(z)                       *)
AMinusSegment[z_] := HoldForm[
   Integrate[A1Minus[z, zp], {zp, z, Infinity},
     GenerateConditions -> False]
    - Integrate[A2Minus[z, zp], {zp, 0, z},
     GenerateConditions -> False]
];
BMinusSegment[z_] := HoldForm[
   Integrate[B1Minus[z, zp], {zp, z, Infinity},
     GenerateConditions -> False]
    - Integrate[B2Minus[z, zp], {zp, 0, z},
     GenerateConditions -> False]
];


(* 15. \:6700\:7ec8 G_-(z)                                                  *)
GmixMinus[z_] := HoldForm[
   I*lambda2*prefactor*
    (
      HankelH1[nu, z]*AMinus[z]
       + HankelH2[Conjugate[nu], z]*BMinus[z]
    )
];


(* 16. \:6700\:7ec8\:7ed3\:679c\:6c47\:603b                                                *)
outputSummary = {
   "derivativeUsed" -> "partial_taup G(taup, tau)",

   "dTaupGGreater" -> dTaupGGreater[taup, tau],
   "dTaupGLess" -> dTaupGLess[taup, tau],

   "zKernelSeg1Plus" -> zKernelSeg1Plus,
   "zKernelSeg2Plus" -> zKernelSeg2Plus,

   "reducedKernelSeg1Plus" -> reducedKernelSeg1Plus,
   "reducedKernelSeg2Plus" -> reducedKernelSeg2Plus,

   "A1Plus" -> A1Plus[z, zp],
   "A2Plus" -> A2Plus[z, zp],
   "B1Plus" -> B1Plus[z, zp],
   "B2Plus" -> B2Plus[z, zp],

   "checkPlusSeg1" -> checkPlusSeg1,
   "checkPlusSeg2" -> checkPlusSeg2,

   "APlus" -> APlus[z],
   "BPlus" -> BPlus[z],
   "APlusSegment" -> APlusSegment[z],
   "BPlusSegment" -> BPlusSegment[z],
   "GmixPlus" -> GmixPlus[z],

   "A1Minus" -> A1Minus[z, zp],
   "A2Minus" -> A2Minus[z, zp],
   "B1Minus" -> B1Minus[z, zp],
   "B2Minus" -> B2Minus[z, zp],

   "AMinus" -> AMinus[z],
   "BMinus" -> BMinus[z],
   "AMinusSegment" -> AMinusSegment[z],
   "BMinusSegment" -> BMinusSegment[z],
   "GmixMinus" -> GmixMinus[z]
};

outputSummary
