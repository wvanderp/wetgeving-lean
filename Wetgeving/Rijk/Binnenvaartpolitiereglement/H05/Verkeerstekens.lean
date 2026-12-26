import Basis.Verwijzing
import Wetgeving.Rijk.Binnenvaartpolitiereglement.H01.Begrippen

/-!
# Binnenvaartpolitiereglement, hoofdstuk 5 en bijlagen 7 en 8: verkeerstekens en markering

Bron en keuzes: zie `H01/Begrippen`. De tekens zelf zijn in de bron afbeeldingen; per teken zijn
hier de code, de groep en de artikelen opgenomen waarnaar bijlage 7 verwijst.
-/

namespace Wetgeving.Binnenvaartpolitiereglement

/-! ## Bijlage 7: de verkeerstekens -/

/-- Bijlage 7: de groepen A–H. -/
inductive Tekengroep where
  /-- Verbodstekens. -/
  | A
  /-- Gebodstekens. -/
  | B
  /-- Beperkingstekens. -/
  | C
  /-- Aanbevelingstekens. -/
  | D
  /-- Aanwijzingstekens. -/
  | E
  /-- Bijkomende tekens (afstand, richting, aanvulling, categorie). -/
  | F
  /-- Tekens aan kunstwerken (bruggen, stuwen, sluizen, hoogte). -/
  | G
  /-- Overige aanduidingen (kilometrering, bewegwijzering, spuien). -/
  | H
  deriving DecidableEq, Repr

/-- Een verkeersteken van bijlage 7: de code (zoals "A.5.1") en de groep. -/
structure Verkeersteken where
  code : String
  groep : Tekengroep
  deriving DecidableEq, Repr

/-- Bijlage 7: alle tekens met een eigen code, met de artikelen waarnaar de bijlage verwijst
(leeg: "geen verwijzing" of geen vermelding). -/
def bijlage7 : List (Verkeersteken × List String) :=
  [(⟨"A.1", .A⟩, ["6.08 a", "6.16 lid 9 a", "6.22 lid 1", "6.25 lid 1", "6.26 lid 4", "6.26 lid 5",
     "6.27 lid 1", "6.28a"]),
   (⟨"A.1a", .A⟩, ["6.22 lid 2"]), (⟨"A.2", .A⟩, ["6.11"]), (⟨"A.3", .A⟩, ["6.11"]),
   (⟨"A.4", .A⟩, ["6.07 lid 1", "6.11 c"]), (⟨"A.4.1", .A⟩, ["6.07 lid 1", "6.11 c"]),
   (⟨"A.5", .A⟩, ["7.02 lid 1 c"]), (⟨"A.5.1", .A⟩, ["7.02 lid 1 k"]),
   (⟨"A.6", .A⟩, ["6.18 lid 5", "7.03 lid 1 b"]), (⟨"A.7", .A⟩, ["7.04 lid 1 b"]),
   (⟨"A.8", .A⟩, ["6.13 lid 6"]), (⟨"A.9", .A⟩, ["6.20 lid 1 e"]), (⟨"A.10", .A⟩, ["6.24 lid 2 a"]),
   (⟨"A.11", .A⟩, ["6.26 lid 4 c", "6.28a lid 1 c"]), (⟨"A.11.1", .A⟩, ["6.26 lid 4 f"]),
   (⟨"A.12", .A⟩, []), (⟨"A.13", .A⟩, []), (⟨"A.14", .A⟩, []), (⟨"A.15", .A⟩, []),
   (⟨"A.16", .A⟩, []), (⟨"A.17", .A⟩, []), (⟨"A.18", .A⟩, []), (⟨"A.19", .A⟩, []),
   (⟨"A.20", .A⟩, []),
   (⟨"B.1", .B⟩, ["6.12"]), (⟨"B.2", .B⟩, ["6.12"]), (⟨"B.3", .B⟩, ["6.12"]), (⟨"B.4", .B⟩, ["6.12"]),
   (⟨"B.5", .B⟩, ["6.26 lid 3 b", "6.28 lid 1"]), (⟨"B.6", .B⟩, []), (⟨"B.7", .B⟩, []),
   (⟨"B.8", .B⟩, []), (⟨"B.9", .B⟩, ["6.16 lid 8"]), (⟨"B.10", .B⟩, []), (⟨"B.11", .B⟩, []), (⟨"B.12", .B⟩, ["7.06a lid 1"]),
   (⟨"C.1", .C⟩, []), (⟨"C.2", .C⟩, []), (⟨"C.3", .C⟩, []), (⟨"C.4", .C⟩, []), (⟨"C.5", .C⟩, []),
   (⟨"D.1a", .D⟩, ["6.25 lid 2", "6.26 lid 4", "6.27 lid 3"]),
   (⟨"D.1b", .D⟩, ["6.25 lid 2", "6.26 lid 4", "6.27 lid 3"]), (⟨"D.2", .D⟩, ["6.24 lid 2 b"]),
   (⟨"D.3", .D⟩, []),
   (⟨"E.1", .E⟩, ["6.08 b", "6.16 lid 10 a", "6.26 lid 4", "6.26 lid 6", "6.27 lid 2", "6.28a"]),
   (⟨"E.2", .E⟩, []), (⟨"E.3", .E⟩, []), (⟨"E.4a", .E⟩, []), (⟨"E.4b", .E⟩, []),
   (⟨"E.5", .E⟩, ["7.02 lid 2", "7.05 lid 1"]), (⟨"E.5.1", .E⟩, ["7.05 lid 2"]),
   (⟨"E.5.2", .E⟩, ["7.05 lid 3"]), (⟨"E.5.3", .E⟩, ["7.05 lid 4"]),
   (⟨"E.5.4", .E⟩, ["7.06 lid 1"]), (⟨"E.5.5", .E⟩, ["7.06 lid 1"]), (⟨"E.5.6", .E⟩, ["7.06 lid 1"]),
   (⟨"E.5.7", .E⟩, ["7.06 lid 1"]), (⟨"E.5.8", .E⟩, ["7.06 lid 1"]), (⟨"E.5.9", .E⟩, ["7.06 lid 1"]),
   (⟨"E.5.10", .E⟩, ["7.06 lid 1"]), (⟨"E.5.11", .E⟩, ["7.06 lid 1"]),
   (⟨"E.5.12", .E⟩, ["7.06 lid 1"]), (⟨"E.5.13", .E⟩, ["7.06 lid 1"]),
   (⟨"E.5.14", .E⟩, ["7.06 lid 1"]), (⟨"E.5.15", .E⟩, ["7.06 lid 1"]),
   (⟨"E.6", .E⟩, ["7.03 lid 2"]), (⟨"E.6.1", .E⟩, ["7.03 lid 3"]), (⟨"E.7", .E⟩, ["7.04 lid 2"]),
   (⟨"E.7.1", .E⟩, []), (⟨"E.8", .E⟩, ["6.13 lid 7", "7.02 lid 1 i"]), (⟨"E.9", .E⟩, []),
   (⟨"E.10", .E⟩, []), (⟨"E.11", .E⟩, []), (⟨"E.12", .E⟩, []), (⟨"E.12.1", .E⟩, []),
   (⟨"E.13", .E⟩, []), (⟨"E.14", .E⟩, []), (⟨"E.15", .E⟩, []), (⟨"E.16", .E⟩, []), (⟨"E.17", .E⟩, []),
   (⟨"E.18", .E⟩, []), (⟨"E.19", .E⟩, []), (⟨"E.20", .E⟩, []), (⟨"E.21", .E⟩, []), (⟨"E.22", .E⟩, []),
   (⟨"E.23", .E⟩, []), (⟨"E.24", .E⟩, []), (⟨"E.25", .E⟩, []),
   (⟨"F.1", .F⟩, []), (⟨"F.2", .F⟩, []), (⟨"F.3", .F⟩, []), (⟨"F.4", .F⟩, []),
   (⟨"G.1", .G⟩, ["6.24", "6.25"]), (⟨"G.2", .G⟩, ["6.26"]), (⟨"G.3", .G⟩, ["6.27"]),
   (⟨"G.4", .G⟩, ["6.28a"]), (⟨"G.5", .G⟩, []),
   (⟨"H.1", .H⟩, []), (⟨"H.2", .H⟩, []), (⟨"H.3", .H⟩, [])]

/-- Het teken met een code, als het in bijlage 7 staat. -/
def teken? (code : String) : Option Verkeersteken :=
  (bijlage7.find? (·.1.code == code)).map (·.1)

/-- Alle codes zijn uniek. -/
theorem bijlage7_uniek : (bijlage7.map (·.1.code)).eraseDups.length = bijlage7.length := by
  decide

/-- De tekens waarnaar het reglement in de artikelen verwijst, staan alle in bijlage 7. -/
def artikeltekens : List String :=
  ["A.1", "A.1a", "A.2", "A.3", "A.4", "A.4.1", "A.5", "A.5.1", "A.6", "A.7", "A.8", "A.9", "A.10",
   "A.11", "A.11.1", "B.1", "B.2", "B.3", "B.4", "B.5", "B.9", "B.12", "D.1a", "D.1b", "D.2", "E.1", "E.5",
   "E.5.1", "E.5.2", "E.5.3", "E.5.4", "E.5.15", "E.6", "E.6.1", "E.7", "E.8", "F.2"]

theorem artikeltekens_bestaan : artikeltekens.all (fun c => (teken? c).isSome) = true := by decide

/-- Bevinding: bijlage 7 verwijst bij E.5.3 (ten hoogste het aangegeven aantal schepen langszij)
naar "artikel 7.05, lid 4". Dat lid gaat over de categorieën E.5.4–E.5.15; het aantal schepen
staat in art. 7.05 lid 5. -/
theorem bijlage7_E5_3 :
    (bijlage7.find? (·.1.code == "E.5.3")).map (·.2) = some ["7.05 lid 4"] := by decide

/-! ## Art. 5.01 en 5.02 -/

/-- Art. 5.01 lid 1: de strekking van een verkeersteken. -/
@[artikel "5.01" 1]
inductive Strekking where
  | verbod | gebod | aanbeveling | inlichting
  /-- Bijlage 8: markering van het vaarwater of van obstakels. -/
  | markering
  deriving DecidableEq, Repr

/-- De strekking per groep. **Interpretatie:** art. 5.01 noemt beperkingstekens (C) niet; zij
geven een inlichting over een beperking (diepte, hoogte, breedte), en de daaruit volgende plicht
komt uit art. 1.06. Tekens aan kunstwerken (G) hebben de strekking van het A-, D- of E-teken dat
zij tonen; G zelf is als inlichting gelezen. -/
def Tekengroep.strekking : Tekengroep → Strekking
  | .A => .verbod
  | .B => .gebod
  | .D => .aanbeveling
  | .C | .E | .F | .G | .H => .inlichting

/-- Art. 5.01 lid 1 en 2: een verbod of gebod (ook als bekendmaking met dezelfde strekking) moet
worden opgevolgd. -/
@[artikel "5.01"]
def art5_01_moetGevolgGeven (s : Strekking) : Bool := s == .verbod || s == .gebod

/-- Art. 5.01 lid 1: met een aanbeveling, inlichting of markering moet rekening worden gehouden. -/
@[artikel "5.01" 1]
def art5_01_rekeningHouden (s : Strekking) : Bool := !art5_01_moetGevolgGeven s

/-- Bevinding: C.5 ("het op het bord voorkomende getal geeft ... de afstand aan die de schepen uit
de oever dienen te blijven") is naar zijn bewoording een gebod, maar staat bij de
beperkingstekens. Als C een inlichting is (5.01 lid 1), hoeft een schip er alleen rekening mee
te houden. -/
theorem art5_01_C5 : art5_01_moetGevolgGeven (Tekengroep.C.strekking) = false := rfl

/-- Art. 5.02: de rangorde van regels. -/
@[artikel "5.02"]
inductive Regelsoort where
  | gedragsregel | verkeersteken | verkeersaanwijzing
  /-- Art. 1.04 en 1.05 (goed zeemanschap) gaan voor alles ("onverminderd"). -/
  | zeemanschap
  deriving DecidableEq, Repr

def Regelsoort.rang : Regelsoort → Nat
  | .gedragsregel => 0 | .verkeersteken => 1 | .verkeersaanwijzing => 2 | .zeemanschap => 3

/-- Art. 5.02: welke van twee tegenstrijdige regels voorgaat. -/
@[artikel "5.02"]
def art5_02_voorrang (a b : Regelsoort) : Regelsoort := if a.rang < b.rang then b else a

/-- Een verkeersaanwijzing (art. 1.19) gaat boven een verkeersteken en een gedragsregel; goed
zeemanschap gaat boven een verkeersaanwijzing. -/
theorem art5_02 :
    art5_02_voorrang .verkeersteken .verkeersaanwijzing = .verkeersaanwijzing ∧
      art5_02_voorrang .gedragsregel .verkeersteken = .verkeersteken ∧
      art5_02_voorrang .verkeersaanwijzing .zeemanschap = .zeemanschap := by decide

/-! ## Bijlage 7, opmerkingen bij A en G -/

/-- Bijlage 7, voetnoot bij A.1: twee boven elkaar geplaatste borden, lichten of vlaggen duiden
een verbod van langere duur aan. Bij bruggen en sluizen geeft art. 6.26 lid 4 en 6.28a lid 1
daaraan de betekenis "wordt niet bediend". -/
def bijlage7_A1_langereDuur (aantalBovenElkaar : Nat) : Bool := decide (2 ≤ aantalBovenElkaar)

/-! ## Bijlage 8: markering van het vaarwater -/

/-- Bijlage 8 onder 1.2 a–f: waar "rechts" en "links" naar worden bepaald. -/
inductive Watertype where
  /-- Rivieren: stroomafwaarts; in getijgebied in de richting van de ebstroom. -/
  | rivier
  /-- Kanalen: naar een lager gelegen pand. -/
  | kanaal
  /-- Zijvaarten en -geulen: naar de hoofdvaarweg. -/
  | zijvaart
  /-- Meren en afgesloten zeearmen: naar de uitgang naar zee of open water. -/
  | meer
  /-- Randmeren van Flevoland: vanaf Amsterdam. -/
  | randmeer
  /-- Zeegaten: naar de Noordzee. -/
  | zeegat
  deriving DecidableEq, Repr

/-- Bijlage 8 onder 2.1: de zijde van een laterale markering. -/
inductive Zijde where
  | rechts | links
  deriving DecidableEq, Repr

/-- Bijlage 8 onder 2.1.1 en 2.1.2: de hoofdmarkering. -/
structure LateraleMarkering where
  /-- Stomp (rechts) of spits (links). -/
  stomp : Bool
  kleur : Kleur
  /-- Topteken: rode cilinder of groene kegel met de top naar boven. -/
  toptekenCilinder : Bool
  /-- Licht: rood of groen isofase of lang schitterlicht. -/
  lichtkleur : Kleur
  deriving DecidableEq, Repr

def bijlage8_lateraal : Zijde → LateraleMarkering
  | .rechts => { stomp := true, kleur := .rood, toptekenCilinder := true, lichtkleur := .rood }
  | .links => { stomp := false, kleur := .groen, toptekenCilinder := false, lichtkleur := .groen }

/-- Bijlage 8 onder 2.1.1 en 2.1.2: rechts even nummers, links oneven. -/
def bijlage8_nummerPast (z : Zijde) (n : Nat) : Bool :=
  match z with
  | .rechts => n % 2 == 0
  | .links => n % 2 == 1

/-- Aan het nummer van een laterale boei is de zijde af te lezen. -/
theorem bijlage8_nummerBepaaltZijde (n : Nat) :
    (bijlage8_nummerPast .rechts n && bijlage8_nummerPast .links n) = false := by
  unfold bijlage8_nummerPast
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

/-- Bijlage 8 onder 1: de kleuren van de soorten markering. -/
inductive Markeringssoort where
  | lateraalRechts | lateraalLinks | splitsing | bijzonder | cardinaal | afzonderlijkGevaar
  | veiligVaarwater
  deriving DecidableEq, Repr

/-- Bijlage 8 onder 1: de kleur van het licht. Splitsing: rood of groen voor het hoofdvaarwater
of wit bij gelijk belang (hier wit); bijzonder: geel; cardinaal, afzonderlijk gevaar en veilig
vaarwater: wit. -/
def Markeringssoort.licht : Markeringssoort → Kleur
  | .lateraalRechts => .rood | .lateraalLinks => .groen
  | .bijzonder => .geel
  | .splitsing | .cardinaal | .afzonderlijkGevaar | .veiligVaarwater => .wit

/-- Bevinding: bijlage 8 onder 4 verwijst voor het topteken van een verboden gebied naar "het
verbodsteken A.1 (bijlage 5)" en voor pictogrammen naar "bijlage 5 onder A en E". De
verkeerstekens staan in bijlage 7; een bijlage 5 bestaat niet (meer). -/
def bijlage8_verwijzingVerbodsteken : String := "bijlage 5"

end Wetgeving.Binnenvaartpolitiereglement
