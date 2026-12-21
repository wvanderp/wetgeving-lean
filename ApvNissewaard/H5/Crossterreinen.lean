import ApvNissewaard.H1.Definities
import wetgeving.RVV1990.H02.Signalen
import wetgeving.Zondagswet.H01.Verboden

/-! # Crossterreinen en verkeer in natuurgebieden (5:32–5:33) -/

namespace Apv.H5

/-- APV 5:32 lid 1. De rit is een training of proef ter voorbereiding van een wedstrijd. -/
inductive Crosshandeling where
  | wedstrijdHouden | wedstrijdDoenHouden | wedstrijdDeelnemen
  | ritHouden | ritDoenHouden | ritDeelnemen | voertuigMetKennelijkDoelAanwezig
  deriving DecidableEq, Repr

/-- APV 5:32 lid 2 onder a–c. -/
inductive Crossbelang where
  | overlastVoorkomenOfBeperken | uiterlijkAanzien | andereMilieuwaarden
  | veiligheidDeelnemers | veiligheidPubliek
  deriving DecidableEq, Repr

/-- APV 5:32 lid 2. Het college kan voor aangewezen terreinen regels stellen voor de
genoemde belangen. -/
def art5_32_lid2_magRegelen (orgaan : Bestuursorgaan) (aangewezen : Bool)
    (_belang : Crossbelang) : Bool :=
  orgaan == .college && aangewezen

/-- APV 5:32 lid 3. Per regeling wordt vastgesteld of deze in de situatie voorziet. -/
structure Art5_32_Samenloop where
  omgevingswet : Bool
  balAfdeling3_9 : Bool
  zondagswet : Bool
  besluitGeluidproduktieSportmotoren : Bool

/-- APV 5:32 leden 1–3. De handeling heeft betrekking op het opgegeven vervoermiddel
en vindt op het opgegeven terrein plaats. -/
def art5_32_overtreding (terrein : H1.Plaats) (voertuig : H1.Vervoermiddel)
    (handeling : Option Crosshandeling) (aangewezen : Bool) (r : Art5_32_Samenloop) : Bool :=
  !decide (H1.art1_1_weg terrein) &&
    (decide (H1.art1_1_motorvoertuig voertuig) || decide (H1.art1_1_bromfiets voertuig)) &&
    handeling.isSome && !aangewezen &&
    !(r.omgevingswet || r.balAfdeling3_9 || r.zondagswet || r.besluitGeluidproduktieSportmotoren)

/-- APV 5:32 lid 3 met Zondagswet art. 3 en 4: de Zondagswet voorziet in de crossrit of
-wedstrijd als het geluid op zondag op meer dan 200 meter hoorbaar is, of als het een openbare
vermakelijkheid is die art. 4 regelt (voor 13 uur, of later als de raad haar heeft verboden). -/
def art5_32_lid3_zondagswet (geluid : Wetgeving.Zondagswet.Art3_Feiten)
    (vermaak : Wetgeving.Zondagswet.Art4_Feiten) : Bool :=
  Wetgeving.Zondagswet.art3_voorziet geluid || Wetgeving.Zondagswet.art4_voorziet vermaak

/-- Een crosswedstrijd met publiek op zondag om 10.00 uur is een situatie waarin de Zondagswet
voorziet (art. 4 lid 1), ook als het geluid niet verder draagt dan 200 meter. -/
example :
    let t : Wetgeving.Zondagswet.Tijdstip := { zondag := true, minuut := 10 * 60 }
    art5_32_lid3_zondagswet { tijdstip := t, hoorbaarTotMeter := 150 }
      { tijdstip := t, openbareVermakelijkheid := true } = true := by decide

/-- APV 5:33 lid 1. Het terrein is toegankelijk voor het publiek of beschikbaar voor recreatie
zoals gespecificeerd in het lid. -/
inductive Natuurterrein where
  | toegankelijkNatuurgebied | toegankelijkPark | toegankelijkPlantsoen | recreatieterrein
  deriving DecidableEq, Repr

/-- APV 5:33 leden 1 en 3. De kwalificatie van voertuig en fiets volgt het verkeersrecht. -/
inductive Natuurvervoer where
  | voertuig (v : H1.Vervoermiddel) (fiets : Bool)
  | paard

/-- APV 5:33 lid 1. -/
def art5_33_lid1_vervoermiddel : Natuurvervoer → Bool
  | .paard => true
  | .voertuig v fiets =>
      decide (H1.art1_1_motorvoertuig v) || decide (H1.art1_1_bromfiets v) || fiets

/-- APV 5:33 lid 2 onder a–c. -/
inductive Natuurbelang where
  | overlastVoorkomen | natuurwaarden | milieuwaarden | veiligheidPubliek
  deriving DecidableEq, Repr

/-- APV 5:33 lid 2. Nadere gebruiksregels op een aangewezen terrein. -/
def art5_33_lid2_magRegelen (orgaan : Bestuursorgaan) (aangewezen : Bool)
    (_belang : Natuurbelang) : Bool :=
  orgaan == .college && aangewezen

/-- APV 5:33 lid 3. De overige hulpverleningsdienst moet volgens art. 29 lid 1 RVV 1990
door de bevoegde minister zijn aangewezen. Bij d en e ligt het betrokken perceel in het terrein. -/
inductive Art5_33_Gebruik where
  | politie | brandweer | geneeskundigeHulpverlening | aangewezenHulpverleningsdienst
  | beheer | onderhoud | exploitatie | wettelijkVerplichtWerk
  | zakelijkGerechtigde | huurder | pachter | bezoekAanGerechtigde | verzorgingGerechtigde
  deriving DecidableEq, Repr

/-- APV 5:33 lid 3 onder a, gelezen met art. 29 lid 1 RVV 1990: de dienst waarvoor het gebruik
plaatsvindt. Interpretatiekeuze: "geneeskundige hulpverlening" (APV) is de "spoedeisende medische
hulpverlening" van het RVV. Letterlijk is de APV ruimer (ook niet-spoedeisende zorg). -/
def art5_33_lid3a_dienst : Art5_33_Gebruik → Option Wetgeving.RVV1990.Art29_Dienst
  | .politie => some .politie
  | .brandweer => some .brandweer
  | .geneeskundigeHulpverlening => some .spoedeisendeMedischeHulpverlening
  | .aangewezenHulpverleningsdienst => some (.andereHulpverleningsdienst true)
  | _ => none

/-- Elk gebruik onder lid 3 onder a hoort bij een dienst die art. 29 lid 1 RVV 1990 noemt. -/
theorem art5_33_lid3a_art29 (g : Art5_33_Gebruik) (d : Wetgeving.RVV1990.Art29_Dienst)
    (h : art5_33_lid3a_dienst g = some d) : Wetgeving.RVV1990.art29_lid1_dienst d = true := by
  cases g <;> simp [art5_33_lid3a_dienst] at h <;> subst h <;> rfl

/-- APV 5:33 lid 5. -/
def art5_33_lid5_ontheffingsorgaan : Bestuursorgaan := .college

/-- APV 5:33 leden 1–5. De uitzondering van lid 4 b vereist zowel een aangewezen stiltegebied
als een motorrijtuig dat in de provinciale regeling als toestel is aangewezen. -/
structure Art5_33_Situatie where
  terrein : Option Natuurterrein
  plaats : H1.Plaats
  rijdtOfBevindtZich : Bool
  vervoer : Natuurvervoer
  aangewezenTerrein : Bool
  gebruikLid3 : Option Art5_33_Gebruik
  aangewezenStiltegebied : Bool
  motorrijtuigAangewezenAlsToestel : Bool
  ontheffing : Bool

/-- APV 5:33 leden 1–5. -/
def art5_33_overtreding (s : Art5_33_Situatie) : Bool :=
  s.terrein.isSome && s.rijdtOfBevindtZich && art5_33_lid1_vervoermiddel s.vervoer &&
    !s.aangewezenTerrein && !s.gebruikLid3.isSome && !decide (H1.art1_1_weg s.plaats) &&
    !(s.aangewezenStiltegebied && s.motorrijtuigAangewezenAlsToestel) && !s.ontheffing

example : art5_33_overtreding ⟨some .toegankelijkPark, {}, true, .paard,
    false, some .verzorgingGerechtigde, false, false, false⟩ = false := by decide

example : art5_33_overtreding ⟨some .toegankelijkPark, {}, true, .paard,
    false, none, true, false, false⟩ = true := by decide

end Apv.H5
