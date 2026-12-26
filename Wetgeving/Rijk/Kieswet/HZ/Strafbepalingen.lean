import Wetgeving.Rijk.Kieswet.HA.Begrippen
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Straffen

/-!
# Kieswet, hoofdstuk Z § 1: strafbepalingen, en de uitzonderingen op de AVG

Bron: BWBR0004627, toestand 1 oktober 2026 (zie `HA/Begrippen.lean`). De geldboetes volgen uit art. 23 Wetboek van Strafrecht.
Het Wetboek van Strafrecht BES is niet uitgewerkt. Hoe ronselen vóór 1 januari 2026 strafbaar was, staat in `HZ/RonselenTot2026.lean`.
-/

namespace Wetgeving.Kieswet

open Wetgeving.WetboekVanStrafrecht (Duur Boetecategorie Feitsoort art23_lid4_bedrag)

/-- De strafbare feiten van hoofdstuk Z § 1. -/
inductive Kiesdelict where
  /-- Art. Z 1: stembiljetten, passen of bewijzen namaken of vervalsen. -/
  | vervalsen
  /-- Art. Z 2: valse stukken gebruiken of in voorraad hebben. -/
  | valseStukkenGebruiken
  /-- Art. Z 2a: opzettelijk en wederrechtelijk de uitslagprogrammatuur binnendringen, beschadigen of haar betrouwbare werking
  beïnvloeden. Sinds 1 augustus 2025. -/
  | programmatuurAantasten
  /-- Art. Z 3: stukken voorhanden hebben om ze wederrechtelijk te gebruiken. -/
  | voorhandenHebben
  /-- Art. Z 4 lid 1: een kiezer omkopen om volmacht te geven. -/
  | omkopenVolmacht
  /-- Art. Z 4 lid 2: een kiezer omkopen of dwingen een lijst te ondersteunen. -/
  | omkopenOndersteuning
  /-- Art. Z 4 lid 3: zich laten omkopen. -/
  | zichLatenOmkopen
  /-- Art. Z 6: als gemachtigde stemmen voor iemand die overleden is. -/
  | stemmenVoorOverledene
  /-- Art. Z 8: volmachten ronselen (`art_Z8_vervuld`). -/
  | ronselen
  /-- Art. Z 8a: in twee lidstaten stemmen voor het Europees Parlement. -/
  | dubbelStemmenEuropa
  /-- Art. Z 9: als werkgever geen gelegenheid geven om te stemmen (art. J 10). -/
  | werkgever
  /-- Art. Z 10: als lid van het stembureau zonder noodzaak afwezig zijn. -/
  | afwezigStembureaulid
  deriving DecidableEq, Repr

/-- De vrijheidsstraf. -/
inductive Vrijheidsstraf where
  | gevangenisstraf (d : Duur)
  | hechtenis (d : Duur)
  | geen
  deriving DecidableEq, Repr

/-- Art. Z 1–Z 10: de maximale vrijheidsstraf of geldboete. -/
@[artikel "Z 1", artikel "Z 2", artikel "Z 2a", artikel "Z 3", artikel "Z 4", artikel "Z 6", artikel "Z 8", artikel "Z 8a", artikel "Z 9",
  artikel "Z 10"]
def art_Z1_Z10_straf : Kiesdelict → Vrijheidsstraf × Boetecategorie
  | .vervalsen | .valseStukkenGebruiken | .programmatuurAantasten => (.gevangenisstraf (.maanden 72), .vierde)
  | .voorhandenHebben => (.gevangenisstraf (.maanden 24), .vierde)
  | .omkopenVolmacht | .omkopenOndersteuning | .zichLatenOmkopen | .ronselen => (.gevangenisstraf (.maanden 6), .derde)
  | .stemmenVoorOverledene | .dubbelStemmenEuropa => (.hechtenis (.maanden 1), .tweede)
  | .werkgever => (.hechtenis (.dagen 14), .tweede)
  | .afwezigStembureaulid => (.geen, .eerste)

/-- Hoort het delict bij "de artikelen Z 1 tot en met Z 4"? Art. Z 2a ligt daartussen. -/
@[artikel "Z 5" 1, artikel "Z 11"]
def Kiesdelict.inZ1totZ4 : Kiesdelict → Bool
  | .vervalsen | .valseStukkenGebruiken | .programmatuurAantasten | .voorhandenHebben | .omkopenVolmacht | .omkopenOndersteuning
  | .zichLatenOmkopen => true
  | _ => false

/-- Art. Z 11: Z 1 tot en met Z 4 en Z 8 zijn misdrijven; Z 6, Z 8a, Z 9 en Z 10 overtredingen. -/
@[artikel "Z 11"]
def art_Z11_soort (d : Kiesdelict) : Feitsoort := if d.inZ1totZ4 || d == .ronselen then .misdrijf else .overtreding

/-- De maximale geldboete in euro op de peildatum. -/
@[artikel "Z 1", artikel "Z 10"]
def Kiesdelict.maximumboete (d : Kiesdelict) : Nat := art23_lid4_bedrag (art_Z1_Z10_straf d).2

/-- Gevangenisstraf staat precies op de misdrijven. -/
theorem art_Z11_pastBijStraf (d : Kiesdelict) :
    art_Z11_soort d = .misdrijf ↔ ∃ x, (art_Z1_Z10_straf d).1 = .gevangenisstraf x := by
  cases d <;> simp [art_Z11_soort, art_Z1_Z10_straf, Kiesdelict.inZ1totZ4]

/-- Ronselen is even zwaar strafbaar als een kiezer omkopen om volmacht te geven, en allebei zijn het misdrijven. Stemmen voor een
overledene is lichter. -/
theorem art_Z8_alsOmkopen : art_Z1_Z10_straf .ronselen = art_Z1_Z10_straf .omkopenVolmacht ∧
    art_Z11_soort .ronselen = art_Z11_soort .omkopenVolmacht ∧
    Kiesdelict.maximumboete .stemmenVoorOverledene < Kiesdelict.maximumboete .ronselen := by decide

/-- Waartoe iemand een kiezer wil bewegen. -/
@[artikel "Z 8"]
inductive Ronseldoel where
  /-- Onder a: het volmachtformulier op de stempas tekenen en de pas afgeven (art. L 14). -/
  | stempasAfgeven
  /-- Hetzelfde met een kiezerspas; ook dat is een volmacht volgens art. L 14 lid 2. -/
  | kiezerspasAfgeven
  /-- Onder b: een verzoekschrift om bij volmacht te stemmen indienen (art. L 8). -/
  | verzoekschriftIndienen
  | anders
  deriving DecidableEq, Repr

/-- Art. Z 8: opzettelijk een persoon benaderen om een volmacht te krijgen. Eén persoon is genoeg. -/
@[artikel "Z 8"]
def art_Z8_vervuld (opzettelijk : Bool) (benaderdePersonen : Nat) (doel : Ronseldoel) : Bool :=
  opzettelijk && decide (1 ≤ benaderdePersonen) && (doel == .stempasAfgeven || doel == .verzoekschriftIndienen)

/-- **Wie een kiezerspas ronselt, valt buiten art. Z 8.** Art. L 14 kent twee passen die in een volmacht kunnen worden omgezet; de
strafbepaling noemt alleen de stempas. -/
theorem art_Z8_kiezerspasNiet (o : Bool) (n : Nat) :
    art_Z8_vervuld o n .kiezerspasAfgeven = false ∧ art_Z8_vervuld true (n + 1) .stempasAfgeven = true := by
  simp [art_Z8_vervuld]

/-- De rechten van art. 28 lid 1 Wetboek van Strafrecht die art. Z 5 noemt. -/
@[artikel "Z 5"]
inductive OntzettingRecht where
  /-- Onder 1°, 2° en 4°. -/
  | nummer1 | nummer2 | nummer4
  /-- Onder 3°: het kiesrecht. -/
  | nummer3
  deriving DecidableEq, Repr

/-- Art. Z 5: ontzetting kan na een misdrijf van Z 1–Z 4. Van het recht onder 3° alleen na Z 1–Z 3 en een vrijheidsstraf van ten
minste een jaar. Art. Z 2a valt in beide reeksen. -/
@[artikel "Z 5"]
def art_Z5_ontzettingMogelijk (d : Kiesdelict) (opgelegdeMaanden : Nat) : OntzettingRecht → Bool
  | .nummer3 => (d == .vervalsen || d == .valseStukkenGebruiken || d == .programmatuurAantasten || d == .voorhandenHebben) &&
      decide (12 ≤ opgelegdeMaanden)
  | _ => d.inZ1totZ4

/-- **Ronselen werd een misdrijf, maar art. Z 5 veranderde niet mee.** Wie een volmacht koopt, kan uit een ambt worden ontzet; wie haar
ronselt niet, hoewel dezelfde straf dreigt. -/
theorem art_Z5_ronselaarNiet (m : Nat) (r : OntzettingRecht) :
    art_Z5_ontzettingMogelijk .ronselen m r = false ∧ art_Z11_soort .ronselen = .misdrijf ∧
      art_Z5_ontzettingMogelijk .omkopenVolmacht m .nummer1 = true := by
  cases r <;> simp [art_Z5_ontzettingMogelijk, Kiesdelict.inZ1totZ4, art_Z11_soort]

/-- Wie de uitslagprogrammatuur aantast, kan net als een vervalser van stembiljetten zijn kiesrecht verliezen, vanaf een jaar
vrijheidsstraf. -/
theorem art_Z2a_alsVervalsen (m : Nat) (r : OntzettingRecht) :
    art_Z1_Z10_straf .programmatuurAantasten = art_Z1_Z10_straf .vervalsen ∧
      art_Z5_ontzettingMogelijk .programmatuurAantasten m r = art_Z5_ontzettingMogelijk .vervalsen m r ∧
      (art_Z5_ontzettingMogelijk .programmatuurAantasten m .nummer3 = true ↔ 12 ≤ m) := by
  refine ⟨rfl, by cases r <;> rfl, by simp [art_Z5_ontzettingMogelijk]⟩

/-! ## De Algemene verordening gegevensbescherming -/

/-- De rechten die de Kieswet soms uitsluit: inzage (art. 15 AVG), rectificatie (16) en beperking (18). -/
inductive AvgRecht where
  | inzage15 | rectificatie16 | beperking18
  deriving DecidableEq, Repr

/-- De bepalingen van de Kieswet die AVG-rechten uitsluiten, met de rechten die vervallen. -/
@[artikel "D 10", artikel "H 16", artikel "I 20", artikel "J 7" 5, artikel "J 7a" 5, artikel "J 9", artikel "J 21",
  artikel "J 25" 7, artikel "J 35" 3, artikel "M 5" 5, artikel "N 38", artikel "Na 40", artikel "O 24", artikel "P 27",
  artikel "R 11", artikel "S 16", artikel "U 19", artikel "V 7" 1]
def avgUitzonderingen : List (String × List AvgRecht) :=
  [("D 10", [.beperking18]), ("J 7", [.beperking18]), ("J 7a", [.rectificatie16, .beperking18]),
    ("M 5", [.rectificatie16, .beperking18])] ++
  (["H 16", "I 20", "J 9", "J 21", "J 25", "J 35", "N 38", "Na 40", "O 24", "P 27", "R 11", "S 16", "U 19", "V 7"].map
    (·, [.inzage15, .rectificatie16, .beperking18]))

/-- Het recht op beperking vervalt overal waar de wet iets uitsluit; inzage blijft in de registratie en de registers. -/
theorem avg_beperkingAltijd : avgUitzonderingen.all (·.2.contains .beperking18) = true := by decide

end Wetgeving.Kieswet
