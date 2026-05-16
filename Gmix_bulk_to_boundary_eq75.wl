(* ::Package:: *)

(* ================================================================ *)
(*  de Sitter\:65f6\:7a7a\:4e0b\:7684\:6df7\:5408\:4f20\:64ad\:5b50\[LongDash]\[LongDash]\:4f53\:5230\:8fb9\:754c\:4f20\:64ad\:5b50\[LongDash]\[LongDash]\:4ee5\:9a8c\:8bc1Chen\:3001Wang\:548cXianyu\:6587\:7ae0\:4e2d\:7684\:5f0f(74)--(75)*)
(*  z  = -k tau,   zp = -k taup,   a = 1 - i eps                    *)
(*  \:6700\:7ec8\:7ed3\:6784:                                                *)
(*    G_\[PlusMinus](k;tau) = (Pi lambda2 H)/(8 k^3) I_\[PlusMinus](z)                    *)
(*    I_\[PlusMinus](z) = Exp[-Pi Im[nu]] z^(3/2) {                            *)
(*       2 Im[ H1[nu,z] Int_0^\[Infinity] dzp/Sqrt[zp]                       *)
(*              H2[Conjugate[nu],zp] Exp[-i a zp] ]                *)
(*       + i H1[nu,z] Int_0^z dzp/Sqrt[zp]                         *)
(*              H2[Conjugate[nu],zp] Exp[\[MinusPlus] i zp]                  *)
(*       - i H2[Conjugate[nu],z] Int_0^z dzp/Sqrt[zp]              *)
(*              H1[nu,zp] Exp[\[MinusPlus] i zp]                              *)
(*    }                                                            *)
(*  upper\:7b26\:53f7\:6807\:8bb0 I_+(z) lower\:7b26\:53f7\:6807\:8bb0I_-(z).                         *)
(* ================================================================ *)


(* 0. \:6e05\:7a7a\:53d8\:91cf\:4e0e\:5168\:6587\:5047\:8bbe                               *)
ClearAll["Global`*"];
$Assumptions = {
   H > 0, k > 0, lambda2 > 0,
   z > 0, zp > 0,
   eps > 0,
   Element[nu, Complexes]
};
aReg = 1 - I*eps;


(* 1.\:57fa\:672c\:5171\:540c\:56e0\:5b50                                                  *)
prefactorI = Exp[-Pi*Im[nu]]*z^(3/2);
prefactorG = (Pi*lambda2*H)/(8*k^3);


(* 2. Hankel\:51fd\:6570\:7684\:7b80\:8bb0                                             *)
H1nu[x_] := HankelH1[nu, x];
H2nuc[x_] := HankelH2[Conjugate[nu], x];


(* 3. i epsilon\:5904\:65b9\:4e0b\:7684\:65e0\:7a77\:79ef\:5206  *)
CIntegral[z_] := HoldForm[
   Integrate[
    H2nuc[zp]*Exp[-I*aReg*zp]/Sqrt[zp],
    {zp, 0, Infinity},
    GenerateConditions -> False
   ]
];


(* 4. \:6709\:9650\:79ef\:5206                                              *)
(* \:7b26\:53f7 = -1 \:7ed9\:5b9a Exp[-i zp], \:7528\:4e8eI_+                         *)
(* \:7b26\:53f7 = +1 \:7ed9\:5b9a Exp[+i zp], \:7528\:4e8eI_-                         *)
FiniteH2[sign_] := HoldForm[
   Integrate[
    H2nuc[zp]*Exp[I*sign*zp]/Sqrt[zp],
    {zp, 0, z},
    GenerateConditions -> False
   ]
];
FiniteH1[sign_] := HoldForm[
   Integrate[
    H1nu[zp]*Exp[I*sign*zp]/Sqrt[zp],
    {zp, 0, z},
    GenerateConditions -> False
   ]
];


(* 5. \:5f0f(75)\:4e2d\:7684I_+(z)\:548cI_-(z)\:5f62\:5f0f                        *)
IPlus[z_] := HoldForm[
   prefactorI*
    (
      2*Im[H1nu[z]*CIntegral[z]]
      + I*H1nu[z]*FiniteH2[-1]
      - I*H2nuc[z]*FiniteH1[-1]
    )
];
IMinus[z_] := HoldForm[
   prefactorI*
    (
      2*Im[H1nu[z]*CIntegral[z]]
      + I*H1nu[z]*FiniteH2[+1]
      - I*H2nuc[z]*FiniteH1[+1]
    )
];


(* 6. \:6df7\:5408\:4f20\:64ad\:5b50                                             *)
GmixPlus[z_] := HoldForm[
   prefactorG*IPlus[z]
];

GmixMinus[z_] := HoldForm[
   prefactorG*IMinus[z]
];


(* 7.(75)\:7684A/B\:5206\:89e3                                                  *)
(* \:6807\:8bb0:                                                            *)
(*    I_\[PlusMinus](z) = Exp[-Pi Im[nu]] z^(3/2)                              *)
(*       [ H1[nu,z] A_\[PlusMinus](z) + H2[Conjugate[nu],z] B_\[PlusMinus](z) ].          *)
(*  2 Im[...] \:9879\:91cd\:65b0\:5199\:4f5c\:ff1a                                            *)
(*    2 Im[X] = -i (X - Conjugate[X]).                              *)
(* \:5bf9\:4e8e\:5b9ez\:548ceps\:ff0c\:5171\:8f6d\:8868\:8fbe\:5f0f\:8bb0\:4f5cCConjugateIntergral                      *)
CConjugateIntegral[z_] := HoldForm[
   Integrate[
    H1nu[zp]*Exp[I*Conjugate[aReg]*zp]/Sqrt[zp],
    {zp, 0, Infinity},
    GenerateConditions -> False
   ]
];
APlus[z_] := HoldForm[
   -I*CIntegral[z] + I*FiniteH2[-1]
];
BPlus[z_] := HoldForm[
   I*CConjugateIntegral[z] - I*FiniteH1[-1]
];
AMinus[z_] := HoldForm[
   -I*CIntegral[z] + I*FiniteH2[+1]
];
BMinus[z_] := HoldForm[
   I*CConjugateIntegral[z] - I*FiniteH1[+1]
];
IPlusAB[z_] := HoldForm[
   prefactorI*
    (
      H1nu[z]*APlus[z]
       + H2nuc[z]*BPlus[z]
    )
];
IMinusAB[z_] := HoldForm[
   prefactorI*
    (
      H1nu[z]*AMinus[z]
       + H2nuc[z]*BMinus[z]
    )
];
GmixPlusAB[z_] := HoldForm[
   prefactorG*IPlusAB[z]
];
GmixMinusAB[z_] := HoldForm[
   prefactorG*IMinusAB[z]
];


(* 8. \:516c\:5f0f(76)--(78)\:7684\:95ed\:5f0f\:7ed3\:6784                                       *)
(* f_nu^\[PlusMinus](z) = z^(nu+1/2)/(2^nu (nu+1/2) Gamma[nu+1])              *)
(*             HypergeometricPFQ[{nu+1/2,nu+1/2,nu+3/2},            *)
(*                               {2nu+1,nu+3/2}, \[MinusPlus] 2 i z]           *)
(* C_nu = i Int_0^\[Infinity] dz/Sqrt[z] H1_nu(z) Exp[+i a z]                *)
(*      -> Sqrt[2 Pi] Exp[i Pi (1/4 - nu/2)] Sec[Pi nu]             *)
(*         after a -> 1.                                            *)
fNuPlus[x_] := (
   x^(nu + 1/2)/
    (2^nu*(nu + 1/2)*Gamma[nu + 1])*
    HypergeometricPFQ[
     {nu + 1/2, nu + 1/2},
     {nu + 3/2, 2*nu + 1},
     -2*I*x
    ]
);
fNuMinus[x_] := (
   x^(nu + 1/2)/
    (2^nu*(nu + 1/2)*Gamma[nu + 1])*
    HypergeometricPFQ[
     {nu + 1/2, nu + 1/2},
     {nu + 3/2, 2*nu + 1},
     +2*I*x
    ]
);
CnuClosed := Sqrt[2*Pi]*Exp[I*Pi*(1/4 - nu/2)]*Sec[Pi*nu];


(* \:516c\:5f0f(76)\:8868\:8fbe\:5f0f\:ff1a\:5f62\:5f0f\:8868\:8fbe\:ff0c\:4f7f\:7528Branch/\:5171\:8f6d\:89c4\:5219\:3002                               *)
IPlusClosed[z_] := HoldForm[
   z^(3/2)*Exp[-Pi*Im[nu]]*
    (
      (
       CnuClosed
        + (Cot[Pi*nu] - I)*fNuPlus[z]
        - Csc[Pi*nu]*fNuMinus[z]
      )*H2nuc[z]
      +
      (
       Conjugate[CnuClosed]
        + (Cot[Pi*Conjugate[nu]] + I)*Conjugate[fNuPlus[z]]
        - Csc[Pi*Conjugate[nu]]*Conjugate[fNuMinus[z]]
      )*H1nu[z]
    )
];


(* 9. \:6700\:7ec8\:7ed3\:679c\:6c47\:603b                                                   *)
outputSummary = {
   "aReg" -> aReg,

   "IPlus" -> IPlus[z],
   "IMinus" -> IMinus[z],

   "GmixPlus" -> GmixPlus[z],
   "GmixMinus" -> GmixMinus[z],

   "APlus" -> APlus[z],
   "BPlus" -> BPlus[z],
   "AMinus" -> AMinus[z],
   "BMinus" -> BMinus[z],

   "IPlusAB" -> IPlusAB[z],
   "IMinusAB" -> IMinusAB[z],

   "GmixPlusAB" -> GmixPlusAB[z],
   "GmixMinusAB" -> GmixMinusAB[z],

   "fNuPlus" -> fNuPlus[z],
   "fNuMinus" -> fNuMinus[z],
   "CnuClosed" -> CnuClosed,
   "IPlusClosed" -> IPlusClosed[z]
};

outputSummary
