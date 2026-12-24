import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Uitdrukkingen

/-!
# Wetboek van Strafvordering, Boek 1, titel IIIC: de deskundige (art. 51i–51m)

Bron: BWBR0001903, toestand 2024-01-01_0, geldend op 9 februari 2024.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-- Een benoeming van een deskundige (art. 51i en 51k). -/
@[artikel "51i", artikel "51k"]
structure Deskundigebenoeming where
  /-- Art. 51i lid 1: specifieke of bijzondere kennis van het terrein. -/
  bijzondereKennis : Bool
  /-- Art. 51i lid 2: de opdracht en de termijn voor het schriftelijk verslag zijn vermeld. -/
  opdrachtVermeld : Bool
  termijnVermeld : Bool
  /-- Art. 51i lid 3: opgedragen naar waarheid, volledig en naar beste inzicht te verslaan. -/
  waarheidOpgedragen : Bool
  /-- Art. 51k: staat in het landelijk register. -/
  inRegister : Bool
  /-- Art. 51k lid 2: gemotiveerd waarom hij deskundig is. -/
  deskundigheidGemotiveerd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 51i en 51k: is de benoeming in orde? Wie niet in het register staat, kan worden benoemd, met een motivering. -/
@[artikel "51i" 1, artikel "51i" 2, artikel "51i" 3, artikel "51i" 4, artikel "51k" 1, artikel "51k" 2]
def Deskundigebenoeming.inOrde (b : Deskundigebenoeming) : Bool :=
  b.bijzondereKennis && b.opdrachtVermeld && b.termijnVermeld && b.waarheidOpgedragen &&
    (b.inRegister || b.deskundigheidGemotiveerd)

/-- Art. 51j lid 1–3: moet de deskundige de opdracht uitvoeren? Alleen verschoning (art. 217–219a) ontslaat hem. De rechter kan
hem geheimhouding opleggen. -/
@[artikel "51j" 1, artikel "51j" 2, artikel "51j" 3]
def art51j_verplicht (doorRechterOpgedragen verschoning : Bool) : Bool := doorRechterOpgedragen && !verschoning

/-- Art. 51j lid 4: de vergoeding uit 's Rijks kas, in euro. Wie op verzoek van de verdachte onderzoek deed, kan die krijgen als het
in het belang van het onderzoek bleek, tot wat een deskundige op vordering van de officier krijgt. -/
@[artikel "51j" 4]
def art51j_vergoeding (gevraagd tariefOfficier : Nat) (opVerzoekVerdachte belangOnderzoek : Bool) : Nat :=
  if opVerzoekVerdachte then if belangOnderzoek then min gevraagd tariefOfficier else 0 else tariefOfficier

vereist WetTarievenInStrafzaken voor art51j_vergoeding omdat "de wijze van vergoeden"

/-- De verdediging krijgt nooit meer vergoed dan het openbaar ministerie zou betalen. -/
theorem art51j_plafond (g t : Nat) (v b : Bool) : art51j_vergoeding g t v b ≤ t := by
  cases v <;> cases b <;> simp [art51j_vergoeding, Nat.min_le_right]

/-- Het verslag van een deskundige (art. 51l). -/
@[artikel "51l"]
structure Deskundigenverslag where
  gemotiveerd : Bool
  /-- Lid 1: methode, betrouwbaarheid en zijn bekwaamheid daarin, "zo mogelijk". -/
  methodeEnBetrouwbaarheid : Bool
  methodeNietMogelijk : Bool := false
  schriftelijk : Bool
  /-- Lid 2: de rechter bepaalde dat het mondeling kan. -/
  mondelingToegestaan : Bool := false
  /-- Lid 3: verklaard naar waarheid, volledig en naar beste inzicht te zijn opgesteld, en op zijn wetenschap gebaseerd. -/
  verklaring : Bool
  opWetenschapGebaseerd : Bool
  deriving DecidableEq, Repr

/-- Art. 51l: voldoet het verslag? -/
@[artikel "51l" 1, artikel "51l" 2, artikel "51l" 3]
def Deskundigenverslag.voldoet (v : Deskundigenverslag) : Bool :=
  v.gemotiveerd && (v.methodeEnBetrouwbaarheid || v.methodeNietMogelijk) && (v.schriftelijk || v.mondelingToegestaan) &&
    v.verklaring && v.opWetenschapGebaseerd

/-- Dwangmiddelen om iemand te laten verklaren. -/
inductive Verklaringsdwang where
  | dagvaarding | medebrenging | gijzeling
  deriving DecidableEq, Repr

/-- Art. 51m lid 1–3: welke dwang tegen een deskundige mogelijk is. De rechter kan hem dagvaarden; art. 213 (medebrenging) geldt
overeenkomstig; gijzeling is uitgesloten. Op de zitting wordt hij beëdigd (lid 2). -/
@[artikel "51m" 1, artikel "51m" 2, artikel "51m" 3]
def art51m_dwang : Verklaringsdwang → Bool
  | .gijzeling => false
  | _ => true

end Wetgeving.WetboekVanStrafvordering
