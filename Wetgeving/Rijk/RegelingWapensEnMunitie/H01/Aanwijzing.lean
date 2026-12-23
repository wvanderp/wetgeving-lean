import Basis.Verwijzing
/-!
# Regeling wapens en munitie, art. 2 en 3: messen en aangewezen voorwerpen

Bron: BWBR0008800, toestand 1 januari 2024 (`BWBR0008800_2024-01-01_0.xml`), geldend op de
peildatum 9 februari 2024. <https://wetten.overheid.nl/BWBR0008800/2024-02-09>

De regeling omschrijft begrippen uit art. 2 van de Wet wapens en munitie (art. 2) en wijst de
voorwerpen van categorie I onder 7° aan (art. 3). De omschrijvingen gaan over waarneembare
kenmerken; die zijn de feiten van `Mes` en `Art3_Kenmerken`.
-/

namespace Wetgeving.RegelingWapensEnMunitie

/-- Hoe het lemmet van een mes naar buiten komt. -/
inductive Opening where
  /-- Een vast lemmet. -/
  | vast
  /-- Openvouwen met de hand, zonder ontgrendelingsmechanisme. -/
  | handmatig
  /-- Door een druk- of vergelijkbaar ontgrendelingsmechanisme zijdelings scharnierend. -/
  | drukknopZijdelings
  /-- Door een mechanisme, een zwaaibeweging of zwaartekracht rechtstandig uit het heft. -/
  | rechtstandig
  /-- Heft in de lengte in tweeën; de delen worden in tegenovergestelde richting opengevouwen. -/
  | gedeeldHeft
  /-- Door lucht-, gas- of veerdruk rechtstandig uit een geleidingscilinder gedreven. -/
  | gedrevenUitCilinder
  deriving DecidableEq, Repr

structure Mes where
  opening : Opening
  /-- Het mes kan worden opgevouwen. -/
  opvouwbaar : Bool
  snijkanten : Nat := 1
  /-- Lengte in opengevouwen toestand, in millimeter. -/
  lengteOpenMm : Nat
  /-- Heft haaks op het lemmet (of zo te plaatsen), bestemd om in de palm te worden gehouden
  terwijl het lemmet tussen de vingers uitsteekt. -/
  heftHaaksInPalm : Bool := false
  /-- Het heft is van een stootplaat voorzien (art. 3 onder d). -/
  stootplaat : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2 lid 1 onder a. -/
@[artikel "2" 1]
def art2_lid1_a_stiletto (m : Mes) : Bool := m.opvouwbaar && m.opening == .drukknopZijdelings

/-- Art. 2 lid 1 onder b. -/
@[artikel "2" 1]
def art2_lid1_b_valmes (m : Mes) : Bool := m.opening == .rechtstandig

/-- Art. 2 lid 1 onder c. -/
@[artikel "2" 1]
def art2_lid1_c_vlindermes (m : Mes) : Bool := m.opening == .gedeeldHeft

/-- Art. 2 lid 1 onder d. -/
@[artikel "2" 1]
def art2_lid1_d_vilmes (m : Mes) : Bool := m.heftHaaksInPalm

/-- Art. 2 lid 1 onder e. -/
@[artikel "2" 1]
def art2_lid1_e_ballistischMes (m : Mes) : Bool := m.opening == .gedrevenUitCilinder

/-- Art. 2 lid 1 onder g: een ploertendoder is een verende of uitschuifbare staaf met een
verzwaard uiteinde. -/
@[artikel "2" 1]
def art2_lid1_g_ploertendoder (verendOfUitschuifbaar verzwaardUiteinde : Bool) : Bool :=
  verendOfUitschuifbaar && verzwaardUiteinde

/-- Art. 2 lid 2: geen wurgstok is een voorwerp voor de serieuze beoefening van vechtsport in
verenigingsverband dat naar constructie of materiaal niet bestemd is om ernstig letsel toe te
brengen. -/
@[artikel "2" 2]
def art2_lid2_wurgstok (verenigingsvechtsport nietVoorErnstigLetsel : Bool) : Bool :=
  !(verenigingsvechtsport && nietVoorErnstigLetsel)

/-- Kenmerken voor art. 3. -/
@[artikel "3"]
structure Art3_Kenmerken where
  /-- a: sprekende gelijkenis in vorm en afmetingen met een vuurwapen of een voor ontploffing
  bestemd voorwerp. -/
  lijktOpVuurwapenOfExplosief : Bool := false
  /-- b: op lijst a of b van bijlage I, of een sprekende gelijkenis daarmee. -/
  opLijstBijlageI : Bool := false
  /-- c: een lucht-, gas- of veerdrukwapen, gewijzigd om het dragen minder zichtbaar te maken. -/
  verborgenLuchtwapen : Bool := false
  /-- e: een laserwapen, ontworpen om permanente blindheid te veroorzaken. -/
  blindmakendeLaser : Bool := false
  /-- f. -/
  werppen : Bool := false
  /-- g: sprekende gelijkenis met een wapen (geen vuurwapen) en niet of slecht detecteerbaar. -/
  slechtDetecteerbaar : Bool := false
  /-- g: vervaardigd voor een regulier, maatschappelijk aanvaard gebruik. -/
  regulierGebruik : Bool := false
  /-- a, b en g: een speelgoedvoorwerp in de zin van Richtlijn 2009/48/EG. -/
  speelgoedRichtlijn : Bool := false
  deriving DecidableEq, Repr

/-- **Art. 3**: aangewezen als voorwerp van categorie I onder 7°. Onderdeel d (stiletto, valmes of
vlindermes met stootplaat) volgt uit het mes. -/
@[artikel "3"]
def art3_aangewezen (k : Art3_Kenmerken) (mes : Option Mes) : Bool :=
  ((k.lijktOpVuurwapenOfExplosief || k.opLijstBijlageI) && !k.speelgoedRichtlijn) ||
    k.verborgenLuchtwapen ||
    (mes.any fun m => m.stootplaat &&
      (art2_lid1_a_stiletto m || art2_lid1_b_valmes m || art2_lid1_c_vlindermes m)) ||
    k.blindmakendeLaser || k.werppen ||
    (k.slechtDetecteerbaar && !k.regulierGebruik && !k.speelgoedRichtlijn)

/-! ## Vrijstellingen van het draagverbod (WWM art. 27 lid 1) -/

/-- Een vrijstelling voor het dragen van een wapen van categorie III of IV. De voorwaarden van
het tweede lid van elk artikel zijn feiten van het geval: gebruik de waarde alleen als eraan is
voldaan. -/
inductive Draagvrijstelling where
  /-- Art. 28: degens, lucht-, gas- en veerdrukwapens en kruisbogen, sport in verenigingsverband,
  niet op de openbare weg. -/
  | art28_sport
  /-- Art. 29 onder a: ter beschikking gestelde lucht-, gas- en veerdrukwapens. -/
  | art29_schietgelegenheid
  /-- Art. 29 onder b: een mes als deel van de duikuitrusting. -/
  | art29_duiksport
  /-- Art. 30: een officieel ceremonieel tenue. -/
  | art30_ceremonieel
  /-- Art. 31: een optocht, met verklaring van geen bedenkingen van de burgemeester. -/
  | art31_optocht
  /-- Art. 32: een erkende studentenweerbaarheidsvereniging. -/
  | art32_studentenweerbaarheid
  deriving DecidableEq, Repr

/-- Een mes dat opvouwbaar is, met de hand opengaat en geen bijzondere vorm heeft, valt onder
geen omschrijving van art. 2. -/
theorem art2_gewoonZakmes (n l : Nat) :
    let m : Mes := { opening := .handmatig, opvouwbaar := true, snijkanten := n, lengteOpenMm := l }
    (art2_lid1_a_stiletto m || art2_lid1_b_valmes m || art2_lid1_c_vlindermes m ||
      art2_lid1_d_vilmes m || art2_lid1_e_ballistischMes m) = false := by
  simp [art2_lid1_a_stiletto, art2_lid1_b_valmes, art2_lid1_c_vlindermes, art2_lid1_d_vilmes,
    art2_lid1_e_ballistischMes]

end Wetgeving.RegelingWapensEnMunitie
