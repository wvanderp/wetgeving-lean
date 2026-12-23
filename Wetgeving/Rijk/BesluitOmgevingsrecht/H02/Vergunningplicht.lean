import Basis.Verwijzing
import Wetgeving.Rijk.BesluitOmgevingsrecht.H02.Inrichting

/-!
# Besluit omgevingsrecht, art. 2.1 lid 2: vergunningplichtige inrichtingen

Bron: BWBR0027464, toestand 1 juli 2023, geldend op 31 december 2023. Vergunningplichtig (Wabo
art. 2.1 lid 1 onder e) zijn inrichtingen met een IPPC-installatie en de inrichtingen die bijlage I
onderdeel B en C als zodanig aanwijst.

Uitgewerkt zijn onderdeel B en de onderdelen 1.4 a en c, 2.7 d–f, m en p, 3.6 en 3.7, 7.5 d,
8.3 i, j en l, 17.3, 19.4, 20.6, 21.3, 24.3 en 26.2: wat bij horeca, sport, recreatie, evenementen en maneges kan
voorkomen, en wat uit `Kenmerken` volgt. De overige onderdelen (industrie, chemie, afvalverwerking,
defensie) staan in `NietUitgewerkt`. Wie een van die bedrijven beoordeelt, vult het onderdeel in.
-/

namespace Wetgeving.BesluitOmgevingsrecht

/-- 17.3: een inrichting voor schieten met vuurwapens of werpen met ontvlambare of ontplofbare
voorwerpen, met de uitzonderingen a–d. -/
structure Schietinrichting where
  traditioneel : Bool := false
  krijgsmachtOfOpenbareDienst : Bool := false
  /-- c: in een gesloten gebouw, met vuurwapens tot 0,5 inch of historische vuurwapens. -/
  geslotenGebouwBeperktKaliber : Bool := false
  sportiefEnRecreatief : Bool := false
  deriving DecidableEq, Repr

/-- 17.3. -/
def Schietinrichting.vergunningplichtig (s : Schietinrichting) : Bool :=
  !(s.traditioneel || s.krijgsmachtOfOpenbareDienst || s.geslotenGebouwBeperktKaliber ||
    s.sportiefEnRecreatief)

/-- Vergunningplichtige onderdelen van bijlage I, onderdeel C, waarvan de voorwaarden hier niet zijn
uitgewerkt. -/
inductive NietUitgewerkt where
  /-- 1.4 b en d: verbrandingsmotoren vanaf 1 MW, straalmotoren of turbines beproeven. -/
  | motorenBeproeven
  /-- 2.7 a–c, g–l, n, o en q–s: andere gassen, gasflessen vullen, gasdruk, begassen, schokgolf. -/
  | overigeGassen
  /-- 4.4 en 5.4: chemische stoffen en brandstoffen, waaronder onbemande tankstations binnen
  20 meter van bepaalde objecten. -/
  | chemieOfBrandstof
  /-- 6.3, 7.5 a–c en e–j: oliën en vetten, kunstmest en mestverwerking. -/
  | vettenOfMeststoffen
  /-- 8.3 a–h, k en m–p: vis- en schelpdierkweek, grote veehouderij, pelsdieren, dierlijke
  bijproducten. -/
  | overigeDieren
  /-- 9.4, 11.4, 12.3, 12.4, 15.2 en 16.4: voeding, mineralen, metaal, hout, textiel en papier. -/
  | industrie
  /-- 13.4 en 14.3: vliegtuigen, schepen, vervoerseenheden met gevaarlijke stoffen, spoor. -/
  | vervoer
  /-- 25.2 en 27.4: tanks inwendig reinigen; zelfstandige bedrijfsafvalwaterzuivering. -/
  | reinigenOfAfvalwater
  /-- 28.10: nuttige toepassing of verwijdering van afvalstoffen, met 37 groepen uitzonderingen. -/
  | afvalverwerking
  /-- 29.3: militaire inrichtingen. -/
  | defensie
  deriving DecidableEq, Repr

/-- Feiten voor art. 2.1 lid 2 die niet al in `Kenmerken` staan. -/
structure Vergunningfeiten where
  /-- Er bevindt zich een IPPC-installatie (bijlage I van de richtlijn industriële emissies). -/
  ippcInstallatie : Bool := false
  /-- 1.4 a: nominaal vermogen in watt van de grootste stookinstallatie op een andere brandstof dan
  aardgas, propaan, butaan, vloeibare brandstof, vergistinggas, of biomassa of houtpellets onder
  15 MW. -/
  andereBrandstofWatt : Nat := 0
  /-- 2.7 d en e: inhoud in liter per opslagtank met propaan of propeen. -/
  propaantanks : List Nat := []
  /-- 2.7 f: het propaan wordt niet uitsluitend in de gasfase onttrokken. -/
  propaanVloeibaarOnttrokken : Bool := false
  /-- 2.7 m. -/
  lpgAfleveren : Bool := false
  /-- 2.7 p: grootste installatie, kilogram ammoniak. -/
  koelingAmmoniakKg : Nat := 0
  /-- 2.7 p: grootste installatie, kilogram propaan of butaan. -/
  koelingPropaanKg : Nat := 0
  /-- 3.6 a: opgeslagen theatervuurwerk, gram onverpakt. -/
  theatervuurwerkGram : Nat := 0
  /-- 3.6 c: in beslag genomen vuurwerk in een politiebureau, gram. -/
  politiebureauVuurwerkGram : Nat := 0
  /-- 3.6 f: noodsignalen, gram netto explosieve massa. -/
  noodsignalenGram : Nat := 0
  /-- 3.6 i: opslag van een andere ontplofbare stof van ADR-klasse 1. -/
  andereOntplofbareStof : Bool := false
  /-- 3.7: de Nederlandse of een bondgenootschappelijke krijgsmacht gebruikt de inrichting. -/
  krijgsmacht : Bool := false
  /-- 8.3 i: paarden, zonder de bijbehorende dieren in opfok jonger dan drie jaar. -/
  paarden : Nat := 0
  /-- 8.3 j: landbouwhuisdieren die niet onder een ander onderdeel vallen, geen pluimvee,
  vleesvarkens of zeugen. -/
  overigeLandbouwhuisdieren : Nat := 0
  /-- 8.3 j. -/
  kinderboerderij : Bool := false
  /-- 8.3 l: levend gewicht in kilogram per week. -/
  slachtenKgPerWeek : Nat := 0
  schieten : Option Schietinrichting := none
  /-- 19.4 a: bezoekers per jaar van een attractiepark in de open lucht. -/
  attractieparkBezoekers : Nat := 0
  /-- 19.4 b: bromfietsen, motorvoertuigen of andere gemotoriseerde voer- of vaartuigen in
  wedstrijdverband of recreatief gebruiken in de open lucht. -/
  gemotoriseerdBuiten : Bool := false
  /-- 19.4 c: plaatsen voor bezoekers in permanente voorzieningen bij wedstrijdsport buiten. -/
  wedstrijdsportBuitenPlaatsen : Nat := 0
  /-- 19.4 d: bezoekers die tegelijk aanwezig kunnen zijn bij muziekuitvoeringen buiten. -/
  muziekBuitenBezoekers : Nat := 0
  nietUitgewerkt : List NietUitgewerkt := []
  deriving DecidableEq, Repr

/-- Hoeveelheid van een groep die wordt opgeslagen. -/
def opgeslagen (k : Kenmerken) (g : Stofgroep) : Nat :=
  ((k.stoffen.filter fun s => s.groep == g && s.handeling == .opslaan).map (·.hoeveelheid)).sum

/-- 1.4 a en c. Het totale motorvermogen van 15 MW telt alle motoren. -/
def cat1_4_vergunningplichtig (k : Kenmerken) (v : Vergunningfeiten) : Bool :=
  decide (20000 < v.andereBrandstofWatt) ||
    decide (15000000 ≤ ((k.elektromotoren ++ k.verbrandingsmotoren).map (·.watt)).sum)

/-- 2.7 d–f, m en p. -/
def cat2_7_vergunningplichtig (v : Vergunningfeiten) : Bool :=
  decide (2 < v.propaantanks.length) || v.propaantanks.any (fun l => decide (13000 < l)) ||
    (!v.propaantanks.isEmpty && v.propaanVloeibaarOnttrokken) || v.lpgAfleveren ||
    decide (1500 < v.koelingAmmoniakKg) || decide (100 < v.koelingPropaanKg)

/-- 3.6 en 3.7: ontplofbare stoffen in inrichtingen van de krijgsmacht tellen niet mee. Onder g
en h gelden aparte grenzen voor vuurwapens en schiethamers: elke regel in `stoffen` telt daarom
apart. -/
def cat3_6_vergunningplichtig (k : Kenmerken) (v : Vergunningfeiten) : Bool :=
  !v.krijgsmacht && (decide (25000 < v.theatervuurwerkGram) ||
    decide (10000000 < opgeslagen k .consumentenvuurwerk) ||
    decide (25000 < v.politiebureauVuurwerkGram) || decide (1000 < opgeslagen k .zwartBuskruit) ||
    decide (50000 < opgeslagen k .rookzwakBuskruit) || decide (50000 < v.noodsignalenGram) ||
    k.stoffen.any (fun s => s.groep == .patronen && s.handeling == .opslaan &&
      decide (250000 < s.hoeveelheid)) || v.andereOntplofbareStof)

/-- 7.5 d: meer dan 600 m³ vaste dierlijke mest. -/
def cat7_5_vergunningplichtig (k : Kenmerken) : Bool :=
  decide (600000 < opgeslagen k .vasteOrganischeMest)

/-- 8.3 i, j en l. -/
def cat8_3_vergunningplichtig (v : Vergunningfeiten) : Bool :=
  decide (100 < v.paarden) || (decide (50 < v.overigeLandbouwhuisdieren) && !v.kinderboerderij) ||
    decide (10000 < v.slachtenKgPerWeek)

/-- 19.4. -/
def cat19_4_vergunningplichtig (v : Vergunningfeiten) : Bool :=
  decide (500000 ≤ v.attractieparkBezoekers) || v.gemotoriseerdBuiten ||
    decide (6000 < v.wedstrijdsportBuitenPlaatsen) || decide (5000 < v.muziekBuitenBezoekers)

/-- 20.6, 21.3, 24.3 en 26.2: de activiteit wijst de inrichting ook als vergunningplichtig aan, met
de drempels van het aanwijzende onderdeel. Windturbines en thermische opwekking noemt 20.6 niet. -/
def Activiteit.vergunningplichtig (a : Activiteit) : Bool :=
  match a with
  | .waterkracht | .stralingsenergie _ | .transformatorstation _ | .ingeperktGebruikGgo _
  | .koolelektroden | .brandbestrijdingOefenen => a.categorie.isSome
  | _ => false

/-- Art. 2.1 lid 2. -/
@[artikel "2.1" 2]
def art2_1_lid2_vergunningplichtig (k : Kenmerken) (v : Vergunningfeiten) : Bool :=
  v.ippcInstallatie || !k.onderdeelB.isEmpty || cat1_4_vergunningplichtig k v ||
    cat2_7_vergunningplichtig v || cat3_6_vergunningplichtig k v || cat7_5_vergunningplichtig k ||
    cat8_3_vergunningplichtig v || v.schieten.any (·.vergunningplichtig) ||
    cat19_4_vergunningplichtig v || k.activiteiten.any (·.vergunningplichtig) ||
    !v.nietUitgewerkt.isEmpty

/-! ## Gevolgen -/

/-- Categorie 18 heeft geen vergunningplichtig onderdeel, en categorie 19 alleen de vier grote
gevallen van 19.4. Horeca met speelautomaten, een dansvloer en een geluidsinstallatie is dus op
zichzelf nooit vergunningplichtig. -/
theorem horeca_nietVergunningplichtig (l : List Activiteit)
    (h : ∀ a ∈ l, (∃ n s, a = .horeca n s) ∨ (∃ n, a = .speelautomaten n) ∨
      a = .dansenSportMuziekZwemmen ∨ a = .recreatieMetGeluid) :
    art2_1_lid2_vergunningplichtig { activiteiten := l } {} = false := by
  have ha : l.any (·.vergunningplichtig) = false := by
    rw [List.any_eq_false]
    intro a ham
    rcases h a ham with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | rfl | rfl <;> simp [Activiteit.vergunningplichtig]
  simp [art2_1_lid2_vergunningplichtig, ha, cat1_4_vergunningplichtig, cat2_7_vergunningplichtig,
    cat3_6_vergunningplichtig, cat7_5_vergunningplichtig, cat8_3_vergunningplichtig,
    cat19_4_vergunningplichtig, opgeslagen]

/-- Een openluchtpodium voor 5.000 bezoekers niet, voor 5.001 wel; een stadion pas boven 6.000
plaatsen; een manege pas boven 100 paarden; een kinderboerderij niet om het aantal dieren. -/
example :
    let v (f : Vergunningfeiten) := art2_1_lid2_vergunningplichtig {} f
    v { muziekBuitenBezoekers := 5000 } = false ∧ v { muziekBuitenBezoekers := 5001 } = true ∧
    v { wedstrijdsportBuitenPlaatsen := 6000 } = false ∧
    v { wedstrijdsportBuitenPlaatsen := 6001 } = true ∧
    v { paarden := 100 } = false ∧ v { paarden := 101 } = true ∧
    v { overigeLandbouwhuisdieren := 60, kinderboerderij := true } = false := by decide

/-- Een schietvereniging is niet vergunningplichtig om het schieten, wel als zij meer dan 1 kg zwart
kruit opslaat. -/
example :
    let v : Vergunningfeiten := { schieten := some { sportiefEnRecreatief := true } }
    art2_1_lid2_vergunningplichtig {} v = false ∧
    art2_1_lid2_vergunningplichtig { stoffen := [⟨.zwartBuskruit, .opslaan, 1001, none⟩] } v = true ∧
    art2_1_lid2_vergunningplichtig {} { schieten := some {} } = true := by decide

/-- 3.7: zwart kruit bij de krijgsmacht telt niet voor 3.6. -/
example :
    let k : Kenmerken := { stoffen := [⟨.zwartBuskruit, .opslaan, 1001, none⟩] }
    cat3_6_vergunningplichtig k {} = true ∧
    cat3_6_vergunningplichtig k { krijgsmacht := true } = false := by decide

end Wetgeving.BesluitOmgevingsrecht
