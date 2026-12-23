import Basis.Verwijzing
/-!
# Wabo, art. 2.2 lid 1: vergunningen uit een gemeentelijke verordening

Toestand `BWBR0024779_2023-04-19_0`, geldend tot en met 31 december 2023. De wet is ingetrokken,
maar art. 2.1a Omgevingsbesluit gebruikt deze lijst nog: zij bepaalt welke gemeentelijke
vergunningplichten sinds 1 januari 2024 als omgevingsvergunningplicht gelden (art. 22.8
Omgevingswet). Voor de APV gaat het om 2:11, 2:12 en 4:11.
-/

namespace Wetgeving.WetAlgemeneBepalingenOmgevingsrecht

/-- Activiteiten waarvoor een verordening een vergunning kan eisen, met de feiten die art. 2.2
lid 1 onderscheidt. Onderdeel a is vervallen. -/
inductive LokaleActiviteit where
  /-- Onder b: ingreep in een bij verordening aangewezen monument. -/
  | verordeningsmonument
  /-- Onder c: slopen in een aangewezen stads- of dorpsgezicht. -/
  | sloopInStadsgezicht
  /-- Onder d: een weg aanleggen of de wijze van aanleg veranderen. `ookPlanologischVerbod`: er
  geldt ook een verbod van art. 2.1 lid 1 onder b (vergunningplicht voor werken in een
  bestemmingsplan, beheersverordening, exploitatieplan of voorbereidingsbesluit). -/
  | wegAanleggenOfVeranderen (ookPlanologischVerbod : Bool)
  /-- Onder e: een uitweg maken, hebben, veranderen of anders gebruiken. -/
  | uitweg
  /-- Onder f. -/
  | alarminstallatie
  /-- Onder g: houtopstand vellen of doen vellen. -/
  | houtopstandVellen
  /-- Onder h en i: handelsreclame op of aan een onroerende zaak, maken of gedogen. -/
  | handelsreclame (zichtbaarVanafPubliekePlaats : Bool)
  /-- Onder j en k: roerende zaken opslaan (of dat gedogen). -/
  | opslagRoerendeZaken (inAangewezenGedeelte : Bool)
  /-- Lid 2: een categorie die de verordening zelf als omgevingsvergunningplichtig aanwijst. -/
  | zelfAangewezen
  /-- Iets anders, zoals een evenement of een terras. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 2.2 lid 1 en 2: de vergunning- of ontheffingplicht voor deze activiteit gold als een
verbod om zonder omgevingsvergunning te handelen. -/
@[artikel "2.2"]
def art2_2_activiteit : LokaleActiviteit → Bool
  | .verordeningsmonument | .sloopInStadsgezicht | .uitweg | .alarminstallatie
  | .houtopstandVellen | .zelfAangewezen => true
  | .wegAanleggenOfVeranderen planologisch => planologisch
  | .handelsreclame zichtbaar => zichtbaar
  | .opslagRoerendeZaken aangewezen => aangewezen
  | .anders => false

end Wetgeving.WetAlgemeneBepalingenOmgevingsrecht
