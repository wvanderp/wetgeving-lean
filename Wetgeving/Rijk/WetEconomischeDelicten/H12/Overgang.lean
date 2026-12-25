import Basis.Verwijzing
import Basis.Kalender
import Wetgeving.Rijk.WetEconomischeDelicten.H01.Wetten

/-!
# Wet op de economische delicten, titel XII en XIII: overgangs- en slotbepalingen

Bron: BWBR0002063, toestand 2024-01-01_0, geldend op 9 februari 2024. Art. 59, 60, 62, 63 en 64–87. Het
overgangsrecht van art. 60–63 is uitgewerkt: het gaat over zaken die in 1951 liepen.
-/

namespace Wetgeving.WetEconomischeDelicten

/-- Art. 59: FIOD-ambtenaren die de Minister van Justitie aanwijst, zijn hulpofficier van justitie, maar alleen
voor de Wet financiële betrekkingen buitenland 1994. -/
@[artikel "59"]
def art59_hulpofficier (fiodAmbtenaar aangewezenDoorJustitie : Bool) (w : Wet) : Bool :=
  fiodAmbtenaar && aangewezenDoorJustitie && w == .wetFinancieleBetrekkingenBuitenland1994

/-! ## Art. 60: zaken onder het Besluit berechting economische delicten -/

/-- Waar een zaak liep toen de wet in werking trad. -/
@[artikel "60"]
inductive Art60_Aanhangig where
  /-- Bij kantonrechter, rechtbank, hof of Hoge Raad. -/
  | bijRechter
  /-- Bij een tuchtrechter voor de prijzen; `alleenEinduitspraak`: er rest alleen nog een einduitspraak. -/
  | bijTuchtrechter (alleenEinduitspraak : Bool)
  | nergens
  deriving DecidableEq, Repr

/-- Wie de zaak verder afdoet, en naar welk recht. -/
@[artikel "60"]
inductive Art60_Vervolg where
  | zelfdeRechterOudRecht
  | tuchtrechterOudRecht
  | rechtbankOpnieuw
  | nieuweWet
  deriving DecidableEq, Repr

/-- Art. 60 leden 2 en 3. Lid 2 laat art. 1 lid 2 Wetboek van Strafrecht (de gunstigste bepaling) onverlet. -/
@[artikel "60"]
def art60_vervolg : Art60_Aanhangig → Art60_Vervolg
  | .bijRechter => .zelfdeRechterOudRecht
  | .bijTuchtrechter true => .tuchtrechterOudRecht
  | .bijTuchtrechter false => .rechtbankOpnieuw
  | .nergens => .nieuweWet

/-- Art. 60 lid 4: loopt er nog geen hoger beroep, dan gaat dat bij uitsluiting naar het gerechtshof. -/
@[artikel "60" 4]
def art60_lid4_naarGerechtshof (hogerBeroepLiepAl : Bool) : Bool := !hogerBeroepLiepAl

/-- Art. 60 lid 5: het openbaar ministerie voert de uitspraken van de tuchtrechter voor de prijzen uit. -/
@[artikel "60" 5]
def art60_lid5_uitvoeringDoorOM (uitspraakTuchtrechterPrijzen : Bool) : Bool := uitspraakTuchtrechterPrijzen

/-- Art. 60 lid 6: de oude bijkomende straffen (art. 1 lid 1, II, onder a en b van het besluit) gelden als die
van art. 7 onder c en a. Het lid verwijst naar "artikel 7, eerste lid", maar art. 7 heeft geen leden. -/
@[artikel "60" 6]
def art60_lid6_nieuwOnderdeel : Char → Option Char
  | 'a' => some 'c'
  | 'b' => some 'a'
  | _ => none

/-! ## Art. 62 en 63: oude voorlopige maatregelen -/

/-- Art. 62 lid 2: wie een voorlopige tuchtmaatregel voor de voedselvoorziening had bevolen. -/
@[artikel "62" 2]
inductive Art62_OudOrgaan where
  | ambtenaarTuchtrechtspraak | tuchtrechterVoedselvoorziening | centraalCollege
  deriving DecidableEq, Repr

/-- Wie wordt geacht de maatregel te hebben bevolen. -/
@[artikel "62" 2]
inductive Art62_NieuwOrgaan where
  | officierVanJustitie | rechtbank | gerechtshof
  deriving DecidableEq, Repr

/-- Art. 62 lid 2 onder a–c. -/
@[artikel "62" 2]
def art62_lid2_geachtBevolenDoor : Art62_OudOrgaan → Art62_NieuwOrgaan
  | .ambtenaarTuchtrechtspraak => .officierVanJustitie
  | .tuchtrechterVoedselvoorziening => .rechtbank
  | .centraalCollege => .gerechtshof

/-- Art. 63 lid 2: een voorlopige maatregel over prijsvoorschriften blijft nog hoogstens zes maanden nadat zij
is genomen. -/
@[artikel "63" 2]
def art63_lid2_vanKracht (genomen d : Dag) : Bool :=
  decide (genomen ≤ d) && decide (d < Kalender.maandenLater genomen 6)

/-- Een besluit of wet die art. 60, 62 en 63 intrekken. -/
@[artikel "60" 1, artikel "62" 1, artikel "63" 1]
def ingetrokkenRegelingen : List (Nat × String) := [
  (60, "Besluit berechting economische delicten (Stb. E 135)"),
  (62, "Besluit voorlopige tuchtmaatregelen voedselvoorziening (Stb. F 284)"),
  (63, "Wet van 24 mei 1947, voorlopige maatregelen prijsvoorschriften (Stb. H 156)")]

/-! ## Titel XIII -/

/-- Art. 64–86: wijzigingen van andere regelingen. Zij zijn in die regelingen verwerkt; de officiële tekst geeft
de inhoud niet meer. -/
@[artikel "64", artikel "65", artikel "66", artikel "67", artikel "68", artikel "69", artikel "70",
  artikel "71", artikel "72", artikel "73", artikel "74", artikel "75", artikel "76", artikel "77",
  artikel "78", artikel "79", artikel "80", artikel "81", artikel "82", artikel "83", artikel "84",
  artikel "85", artikel "86"]
def wijzigingsartikel (n : Nat) : Bool := decide (64 ≤ n ∧ n ≤ 86)

/-- Art. 87 lid 1: de inwerkingtreding kan per groep delicten en per voorschrift verschillen. `besluit` geeft
de datum die de Kroon voor een voorschrift heeft bepaald. -/
@[artikel "87" 1]
def art87_lid1_inWerking {V : Type} (besluit : V → Option Dag) (v : V) (d : Dag) : Bool :=
  (besluit v).any fun b => decide (b ≤ d)

/-- Art. 87 lid 2: de citeertitel. -/
@[artikel "87" 2]
def art87_lid2_citeertitel : String := "Wet op de economische delicten"

end Wetgeving.WetEconomischeDelicten
