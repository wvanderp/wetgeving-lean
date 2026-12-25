import Wetgeving.Rijk.WetInlichtingenEnVeiligheidsdiensten2017.H02.Taken

/-!
# Wiv 2017, hoofdstuk 2: coördinator, commissie CVIN en ambtenaren (art. 4, 5, 7 en 13–16)

Bron: zie `H01/Begrippen.lean`.
-/

namespace Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017

/-- Voor wie bepalingen over ambtenaren gelden (art. 13–15, 91, 92 en 104). -/
@[artikel "13", artikel "14", artikel "15"]
inductive Functionaris where
  | ambtenaarDienst (d : Dienst)
  /-- De korpschef, politiechef, commandant enz. van art. 91 lid 1 en 92 lid 1 zelf. -/
  | hoofdAndereInstantie
  /-- Door de minister aangewezen ondergeschikte (art. 91 lid 2 en 92 lid 2). -/
  | aangewezenOndergeschikte
  | coordinator
  | ondergeschikteCoordinator
  | lidCommissieVanToezicht
  | lidToetsingscommissie
  | secretariaatCommissieVanToezicht
  | ander
  deriving DecidableEq, Repr

/-- Art. 4 lid 3–5 en 5 lid 3: wat de coördinator doet. -/
@[artikel "4" 3, artikel "4" 4, artikel "5" 3]
inductive Coordinatorstaak where
  | overlegVoorbereiden | uitvoeringCoordineren | ministersInKennisStellen | commissieVoorzitten
  /-- Gegevens verzamelen met een bijzondere bevoegdheid. -/
  | bijzondereBevoegdheidInzetten
  deriving DecidableEq, Repr

/-- Art. 4 lid 3, 4 en 6 en 5 lid 3: voor de coördinator geldt hoofdstuk 3 zonder § 3.2.5; bijzondere bevoegdheden heeft hij
dus niet. -/
@[artikel "4" 3, artikel "4" 4, artikel "4" 6, artikel "5" 3]
def Coordinatorstaak.toegekend : Coordinatorstaak → Bool
  | .bijzondereBevoegdheidInzetten => false
  | _ => true

/-- Art. 4 lid 2: benoemd bij koninklijk besluit op gemeenschappelijke voordracht van de betrokken ministers. -/
@[artikel "4" 1, artikel "4" 2]
def art4_benoeming (koninklijkBesluit : Bool) (voordrachtVan : List Minister) : Bool :=
  koninklijkBesluit && betrokkenMinisters.all (voordrachtVan.contains ·)

/-- De minister-president kan zijn eigen coördinator niet alleen voordragen. -/
theorem art4_nietAlleen : art4_benoeming true [Taakdrager.coordinator.minister] = false ∧
    Coordinatorstaak.bijzondereBevoegdheidInzetten.toegekend = false := by decide

/-- Art. 5 lid 2: de ministeries in de commissie. -/
@[artikel "5" 1, artikel "5" 2]
def art5_lid2_ministeries : List Minister :=
  [.algemeneZaken, .binnenlandseZaken, .defensie, .buitenlandseZaken, .veiligheidEnJustitie]

/-- De ambtelijke commissie bestaat uit dezelfde departementen als het ministerieel overleg over de onderzoekstaken (art. 3
lid 2). -/
theorem art5_spiegeltArt3 (m : Minister) :
    art5_lid2_ministeries.contains m = (art3_deelnemers true []).contains m := by cases m <;> decide

/-- Art. 5 lid 5: extra taken voor de commissie: een besluit van de betrokken ministers samen, geplaatst in de Staatscourant. -/
@[artikel "5" 5]
def art5_lid5_extraTaak (besluitVan : List Minister) (inStaatscourant : Bool) : Bool :=
  betrokkenMinisters.all (besluitVan.contains ·) && inStaatscourant

/-- Voor een extra taak is het hele ministerieel driemanschap nodig. -/
theorem art5_lid5_samen (m : Minister) (s : Bool) : art5_lid5_extraTaak [m] s = false := by cases m <;> cases s <;> decide

/-- Art. 7: wie de coördinator medewerking en inlichtingen verschuldigd is. -/
@[artikel "7"]
inductive Medewerkingsplichtige where
  | hoofdDienst (d : Dienst)
  | vertegenwoordigerInCommissie (m : Minister)
  deriving DecidableEq, Repr

@[artikel "7"]
def Medewerkingsplichtige.plicht : Medewerkingsplichtige → Bool
  | .hoofdDienst _ => true
  | .vertegenwoordigerInCommissie m => art5_lid2_ministeries.contains m

/-- Een genodigde uit een ander ministerie heeft die plicht niet; de vertegenwoordiger van elke deelnemende minister wel. -/
theorem art7_genodigde : (Medewerkingsplichtige.vertegenwoordigerInCommissie .ander).plicht = false ∧
    ∀ m ∈ art3_deelnemers true [], (Medewerkingsplichtige.vertegenwoordigerInCommissie m).plicht = true := by decide

/-! ## Art. 13: geen opsporing -/

/-- Art. 13: mag deze functionaris strafbare feiten opsporen terwijl hij voor de dienst werkt? Ambtenaren van de diensten
hebben die bevoegdheid nooit; wie bij de politie werkt, houdt haar buiten zijn werk voor de dienst. -/
@[artikel "13" 1, artikel "13" 2]
def art13_magOpsporen (f : Functionaris) (elders bijWerkVoorDienst : Bool) : Bool :=
  match f with
  | .ambtenaarDienst _ => false
  | .hoofdAndereInstantie | .aangewezenOndergeschikte => elders && !bijWerkVoorDienst
  | _ => elders

/-- **De scheiding tussen inlichtingenwerk en opsporing is volledig**: wie voor een dienst werkt, spoort op dat moment niet op. -/
theorem art13_scheiding (f : Functionaris) (d : Dienst) (e : Bool)
    (h : f = .ambtenaarDienst d ∨ f = .hoofdAndereInstantie ∨ f = .aangewezenOndergeschikte) :
    art13_magOpsporen f e true = false := by
  rcases h with rfl | rfl | rfl <;> cases e <;> rfl

/-! ## Art. 14: reisverbod -/

/-- Art. 14 lid 1: het land van bestemming. -/
@[artikel "14" 1]
structure Bestemming where
  gewapendConflict : Bool
  /-- Onder b: aangewezen bij regeling van de betrokken ministers samen. -/
  aangewezen : Bool
  deriving DecidableEq, Repr

/-- Art. 14 lid 1 en 3 en 104 (met 33 lid 4): voor wie het reisverbod geldt. De hoofden van art. 91 lid 1 zelf staan er niet
bij: art. 14 lid 3 noemt alleen de krachtens het tweede lid aangewezenen. -/
@[artikel "14" 1, artikel "14" 3, artikel "104"]
def reisverbodGeldt : Functionaris → Bool
  | .hoofdAndereInstantie | .ander => false
  | _ => true

/-- Wie ontheffing van het reisverbod verleent (art. 14 lid 2 en 104). -/
@[artikel "14" 2, artikel "104"]
def ontheffingVerlener : Functionaris → Option Minister
  | .ambtenaarDienst d => some d.minister
  | .coordinator | .ondergeschikteCoordinator => some Taakdrager.coordinator.minister
  | .lidCommissieVanToezicht | .lidToetsingscommissie | .secretariaatCommissieVanToezicht => some .algemeneZaken
  | _ => none

/-- Art. 14 lid 1 en 2: de reis mag in functie, met ontheffing, of als het verbod niet geldt. -/
@[artikel "14" 1, artikel "14" 2]
def art14_reisToegestaan (f : Functionaris) (b : Bestemming) (inFunctie : Bool)
    (ontheffingVan : Option Minister) (dringendBelang staatsbelangVerzetZich : Bool) : Bool :=
  !reisverbodGeldt f || !(b.gewapendConflict || b.aangewezen) || inFunctie ||
    (ontheffingVan.isSome && ontheffingVan == ontheffingVerlener f && dringendBelang && !staatsbelangVerzetZich)

/-- **De ontheffing van een toezichthouder komt niet van een minister op wie hij toezicht houdt voor een dienst.** Alleen de
minister-president kan haar geven. Helemaal los van het toezicht staat ook die niet: hij is de betrokken minister van de
coördinator. -/
theorem art104_onafhankelijk (f : Functionaris) (d : Dienst)
    (h : f ∈ [Functionaris.lidCommissieVanToezicht, .lidToetsingscommissie, .secretariaatCommissieVanToezicht]) :
    art14_reisToegestaan f ⟨true, false⟩ false (some d.minister) true false = false ∧
      art14_reisToegestaan f ⟨true, false⟩ false (some .algemeneZaken) true false = true := by
  revert f; cases d <;> decide

/-- Van een ondergeschikte die krachtens art. 91 lid 2 is aangewezen, zegt art. 14 lid 3 niet welke minister ontheft. "Onze
betrokken Minister" is dan wel te vinden via de dienst waarvoor hij werkt, maar niet via hemzelf. -/
theorem art14_lid3_verlenerOngenoemd : reisverbodGeldt .aangewezenOndergeschikte = true ∧
    ontheffingVerlener .aangewezenOndergeschikte = none := by decide

/-! ## Art. 15 en 16 -/

/-- Art. 15 lid 2 en 4: een aangenomen identiteit voor de eigen veiligheid; het hoofd van de dienst staat haar toe en er is
aantekening van (lid 3). -/
@[artikel "15" 1, artikel "15" 2, artikel "15" 3, artikel "15" 4]
def art15_aangenomenIdentiteit (f : Functionaris) (toegestaanDoorHoofd voorVeiligheid aantekening : Bool) : Bool :=
  (match f with | .ambtenaarDienst _ | .aangewezenOndergeschikte => true | _ => false) &&
    toegestaanDoorHoofd && voorVeiligheid && aantekening

/-- De coördinator en de toezichthouders vallen wel onder het reisverbod, maar kunnen geen aangenomen identiteit krijgen. -/
theorem art15_nietVoorToezicht (f : Functionaris) (t v a : Bool)
    (h : f ∈ [Functionaris.coordinator, .lidCommissieVanToezicht, .lidToetsingscommissie]) :
    reisverbodGeldt f = true ∧ art15_aangenomenIdentiteit f t v a = false := by
  revert f; cases t <;> cases v <;> cases a <;> decide

/-- Art. 16: nadere regels over organisatie, werkwijze en beheer van een dienst stelt alleen de eigen minister. -/
@[artikel "16"]
def art16_nadereRegels (d : Dienst) (m : Minister) : Bool := m == d.minister

theorem art16_eigenMinister (d : Dienst) : art16_nadereRegels d d.minister = true ∧
    art16_nadereRegels d d.andere.minister = false := by
  cases d <;> decide

end Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017
