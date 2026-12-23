import Wetgeving.Rijk.Kieswet.HA.Begrippen
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Straffen

/-!
# Kieswet, hoofdstuk Z § 1: strafbepalingen, en de uitzonderingen op de AVG

Bron: BWBR0004627, toestand 20 juni 2023 (zie `HA/Begrippen.lean`). De geldboetes volgen uit art. 23 Wetboek van Strafrecht.
Het Wetboek van Strafrecht BES is niet uitgewerkt.
-/

namespace Wetgeving.Kieswet

open Wetgeving.WetboekVanStrafrecht (Duur Boetecategorie Feitsoort art23_lid4_bedrag)

/-- De strafbare feiten van hoofdstuk Z § 1. -/
inductive Kiesdelict where
  /-- Art. Z 1: stembiljetten, passen of bewijzen namaken of vervalsen. -/
  | vervalsen
  /-- Art. Z 2: valse stukken gebruiken of in voorraad hebben. -/
  | valseStukkenGebruiken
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
  /-- Art. Z 8: stelselmatig volmachten ronselen. -/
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
@[artikel "Z 1", artikel "Z 2", artikel "Z 3", artikel "Z 4", artikel "Z 6", artikel "Z 8", artikel "Z 8a", artikel "Z 9",
  artikel "Z 10"]
def art_Z1_Z10_straf : Kiesdelict → Vrijheidsstraf × Boetecategorie
  | .vervalsen | .valseStukkenGebruiken => (.gevangenisstraf (.maanden 72), .vierde)
  | .voorhandenHebben => (.gevangenisstraf (.maanden 24), .vierde)
  | .omkopenVolmacht | .omkopenOndersteuning | .zichLatenOmkopen => (.gevangenisstraf (.maanden 6), .derde)
  | .stemmenVoorOverledene | .dubbelStemmenEuropa => (.hechtenis (.maanden 1), .tweede)
  | .ronselen => (.hechtenis (.maanden 1), .derde)
  | .werkgever => (.hechtenis (.dagen 14), .tweede)
  | .afwezigStembureaulid => (.geen, .eerste)

/-- Art. Z 11: Z 1 tot en met Z 4 zijn misdrijven, Z 6 tot en met Z 10 overtredingen. -/
@[artikel "Z 11"]
def art_Z11_soort : Kiesdelict → Feitsoort
  | .vervalsen | .valseStukkenGebruiken | .voorhandenHebben | .omkopenVolmacht | .omkopenOndersteuning
  | .zichLatenOmkopen => .misdrijf
  | _ => .overtreding

/-- De maximale geldboete in euro op de peildatum. -/
@[artikel "Z 1", artikel "Z 10"]
def Kiesdelict.maximumboete (d : Kiesdelict) : Nat := art23_lid4_bedrag (art_Z1_Z10_straf d).2

/-- Gevangenisstraf staat precies op de misdrijven. -/
theorem art_Z11_pastBijStraf (d : Kiesdelict) :
    art_Z11_soort d = .misdrijf ↔ ∃ x, (art_Z1_Z10_straf d).1 = .gevangenisstraf x := by
  cases d <;> simp [art_Z11_soort, art_Z1_Z10_straf]

/-- Op ronselen staat een boete van dezelfde categorie als op het omkopen voor een volmacht; op stemmen voor een overledene een
lagere. -/
theorem art_Z8_boete : Kiesdelict.maximumboete .ronselen = Kiesdelict.maximumboete .omkopenVolmacht ∧
    Kiesdelict.maximumboete .stemmenVoorOverledene < Kiesdelict.maximumboete .ronselen := by decide

/-- De rechten van art. 28 lid 1 Wetboek van Strafrecht die art. Z 5 noemt. -/
@[artikel "Z 5"]
inductive OntzettingRecht where
  /-- Onder 1°, 2° en 4°. -/
  | nummer1 | nummer2 | nummer4
  /-- Onder 3°: het kiesrecht. -/
  | nummer3
  deriving DecidableEq, Repr

/-- Art. Z 5: ontzetting kan na een misdrijf van Z 1–Z 4. Van het recht onder 3° alleen na Z 1–Z 3 en een vrijheidsstraf van ten
minste een jaar. -/
@[artikel "Z 5"]
def art_Z5_ontzettingMogelijk (d : Kiesdelict) (opgelegdeMaanden : Nat) : OntzettingRecht → Bool
  | .nummer3 => (d == .vervalsen || d == .valseStukkenGebruiken || d == .voorhandenHebben) &&
      decide (12 ≤ opgelegdeMaanden)
  | _ => art_Z11_soort d == .misdrijf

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
