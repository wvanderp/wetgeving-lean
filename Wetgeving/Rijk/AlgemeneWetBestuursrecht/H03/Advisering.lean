import Basis.Tijd
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H03.Zorgvuldigheid

/-!
# Awb, afdeling 3.3 (art. 3:5–3:9a): advisering

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0005537/2024-02-09>

Hoe een advies in de motivering doorwerkt, staat in art. 3:49 en 3:50 (afdeling 3.7) en hoort hier niet bij.
-/

namespace Wetgeving.Awb

/-- Wie adviseert (art. 3:5). -/
@[artikel "3:5"]
structure Art3_5_Raadgever where
  /-- Lid 1: bij of krachtens wettelijk voorschrift belast met adviseren over besluiten van een bestuursorgaan. -/
  wettelijkBelast : Bool
  /-- Lid 1: werkzaam onder verantwoordelijkheid van dat bestuursorgaan, zoals een eigen ambtenaar. -/
  onderVerantwoordelijkheid : Bool
  /-- Lid 2: het gaat om het horen van de Raad van State. -/
  horenRaadVanState : Bool := false
  deriving DecidableEq, Repr

vereist Grondwet art "73" lid 1 voor Art3_5_Raadgever omdat "lid 2: het horen van de Raad van State"

/-- Art. 3:5 lid 1: "adviseur" in de zin van afdeling 3.3. -/
@[artikel "3:5" 1]
def art3_5_lid1_adviseur (r : Art3_5_Raadgever) : Bool := r.wettelijkBelast && !r.onderVerantwoordelijkheid

/-- Waarover wordt geadviseerd: een handeling van een bestuursorgaan (art. 3:1) of een voorstel van wet (art. 3:9a). -/
@[artikel "3:9a"]
inductive Art3_9a_Onderwerp where
  | handeling (h : Art3_1_Handeling) (aardVerzetZich : Bool := false)
  | wetsvoorstel
  deriving DecidableEq, Repr

/-- Art. 3:1, 3:5 en 3:9a: is afdeling 3.3 van toepassing, zo nodig van overeenkomstige toepassing? -/
@[artikel "3:5" 1, artikel "3:5" 2, artikel "3:9a"]
def afdeling3_3_geldt (o : Art3_9a_Onderwerp) (r : Art3_5_Raadgever) : Bool :=
  art3_5_lid1_adviseur r && !r.horenRaadVanState &&
    match o with
    | .handeling h aard => art3_1_afdelingGeldt h 3 aard
    | .wetsvoorstel => true

/-- Art. 3:6 lid 1: de termijn voor het advies. Een wettelijke termijn gaat voor. Anders geldt de termijn die het
bestuursorgaan aangeeft, tenzij die zo kort is dat de adviseur zijn taak niet naar behoren kan vervullen (`teKort`, open
norm). `T` is het soort termijn. -/
@[artikel "3:6" 1]
def art3_6_lid1_termijn {T : Type} (wettelijk aangegeven : Option T) (teKort : T → Bool) : Option T :=
  match wettelijk with
  | some t => some t
  | none => aangegeven.filter fun t => !teKort t

/-- Een termijn van het bestuursorgaan verandert een wettelijke termijn niet. -/
theorem art3_6_wettelijkGaatVoor {T : Type} (t : T) (a : Option T) (k : T → Bool) :
    art3_6_lid1_termijn (some t) a k = some t := rfl

/-- Art. 3:6 lid 2: op dag `nu` staat het ontbreken van het advies in de weg aan het besluit. Na de laatste dag van de
termijn is dat op zichzelf niet meer zo. Zonder termijn (`none`) geeft lid 2 geen moment waarop het advies te laat is;
hier blijft het ontbreken dan een beletsel. Volgens een andere lezing is het advies ook te laat als een redelijke tijd is
verstreken. -/
@[artikel "3:6" 2]
def art3_6_lid2_ontbrekenBelet (laatsteDag uitgebracht : Option Dag) (nu : Dag) : Bool :=
  !uitgebracht.any (· ≤ nu) && !laatsteDag.any (· < nu)

/-- Na de termijn kan het besluit zonder advies worden genomen. Lid 2 zegt alleen iets over "het enkele ontbreken": is de
kennis uit het advies nodig, dan kan art. 3:2 nog steeds in de weg staan. -/
theorem art3_6_lid2_naTermijn (laatste nu : Dag) (u : Option Dag) (h : laatste < nu) :
    art3_6_lid2_ontbrekenBelet (some laatste) u nu = false := by simp [art3_6_lid2_ontbrekenBelet, h]

/-- Art. 3:7: de adviseur krijgt, ook zonder erom te vragen, de gegevens die nodig zijn voor een goede vervulling van
zijn taak (lid 1). Een gegeven mag ontbreken als art. 5.1 Wet open overheid, overeenkomstig toegepast, dat rechtvaardigt
(lid 2; `magAchterwegeBlijven`). -/
@[artikel "3:7" 1, artikel "3:7" 2]
def art3_7_voldaan {G : Type} [DecidableEq G] (nodig verstrekt : List G) (magAchterwegeBlijven : G → Bool) : Bool :=
  nodig.all fun g => verstrekt.contains g || magAchterwegeBlijven g

vereist WetOpenOverheid art "5.1" voor art3_7_voldaan omdat "lid 2: van overeenkomstige toepassing"

/-- Art. 3:8: in of bij het besluit wordt elke adviseur vermeld die advies heeft uitgebracht. -/
@[artikel "3:8"]
def art3_8_voldaan {A : Type} [DecidableEq A] (brachtenAdviesUit vermeld : List A) : Bool :=
  brachtenAdviesUit.all (vermeld.contains ·)

/-- Een onderzoek naar feiten en gedragingen door een adviseur (art. 3:9). -/
@[artikel "3:9"]
structure Art3_9_Onderzoek where
  besluitBerustErop : Bool
  /-- De uitkomst van de controle door het bestuursorgaan: was het onderzoek zorgvuldig? `none`: niet nagegaan. -/
  zorgvuldigBevonden : Option Bool
  deriving DecidableEq, Repr

/-- Art. 3:9: berust het besluit op het onderzoek, dan moet het bestuursorgaan zich ervan hebben vergewist dat het
zorgvuldig is verricht. Niet nagaan is dus onvoldoende, en een onzorgvuldig bevonden onderzoek ook. -/
@[artikel "3:9"]
def art3_9_voldaan (o : Art3_9_Onderzoek) : Bool := !o.besluitBerustErop || o.zorgvuldigBevonden == some true

/-- Art. 3:7–3:9 voor één adviseur, als afdeling 3.3 geldt. Geldt zij niet, dan stelt zij geen eisen; de zorgvuldigheid
van art. 3:2 blijft wel gelden waar afdeling 3.2 van toepassing is. -/
@[artikel "3:7", artikel "3:8", artikel "3:9"]
def afdeling3_3_voldaan (o : Art3_9a_Onderwerp) (r : Art3_5_Raadgever)
    (gegevensVerstrekt bijAdviesVermeld : Bool) (onderzoek : Option Art3_9_Onderzoek) : Bool :=
  !afdeling3_3_geldt o r || (gegevensVerstrekt && bijAdviesVermeld && onderzoek.all art3_9_voldaan)

/-- Voor een eigen ambtenaar en voor een deskundige zonder wettelijke adviestaak geldt afdeling 3.3 niet. -/
theorem afdeling3_3_geenAdviseur (o : Art3_9a_Onderwerp) (r : Art3_5_Raadgever)
    (h : r.wettelijkBelast = false ∨ r.onderVerantwoordelijkheid = true) : afdeling3_3_geldt o r = false := by
  rcases h with h | h <;> simp [afdeling3_3_geldt, art3_5_lid1_adviseur, h]

/-- Bij algemeen verbindende voorschriften geldt afdeling 3.3 onverkort, anders dan afdeling 3.2: art. 3:1 lid 1 noemt
haar niet, dus de aard van het besluit kan haar niet opzijzetten. -/
theorem afdeling3_3_algemeenVerbindendVoorschrift (aard : Bool) (r : Art3_5_Raadgever)
    (h : art3_5_lid1_adviseur r = true) (hr : r.horenRaadVanState = false) :
    afdeling3_3_geldt (.handeling .algemeenVerbindendVoorschrift aard) r = true := by
  simp [afdeling3_3_geldt, h, hr, art3_1_afdelingGeldt]

end Wetgeving.Awb
