import Wetgeving.Rijk.Provinciewet.H04c.Ombudsman
import Wetgeving.Rijk.Waterschapswet.H06a.Ombudsman
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Treffen
import Wetgeving.Rijk.WetNationaleOmbudsman.H01.EigenVoorziening
import Wetgeving.Rijk.WetNationaleOmbudsman.H02.Substituut
import Wetgeving.Rijk.WetNationaleOmbudsman.H03.Onderzoek

/-!
# De Wet Nationale ombudsman naast de Gemeentewet, Provinciewet, Waterschapswet en Wet gemeenschappelijke regelingen
-/

namespace Wetgeving.WetNationaleOmbudsman

/-! ## Wie behandelt de klacht? -/

/-- **De drie wetten en deze wet passen op elkaar: er is altijd precies één ombudsman.** Koos de raad voor een eigen of gezamenlijke instantie, dan valt de gemeente buiten art. 1a lid 1 onder b; koos hij niets, dan erbinnen.
Voor provincies, waterschappen en samenwerkingsverbanden is het net zo. -/
theorem sluitend (g : Gemeentewet.Klachtinstantie) (p : Provinciewet.Klachtinstantie) (w : Waterschapswet.Klachtinstantie) (aangewezen : Bool)
    (h : WetGemeenschappelijkeRegelingen.Hoofdstuk) :
    (({ orgaan := .decentraal .gemeente, instantie := g.volgensAwb } : Gedraging).onderDeWet = true ↔ g = .nationaleOmbudsman) ∧
    (({ orgaan := .decentraal .provincie, instantie := p.volgensAwb } : Gedraging).onderDeWet = true ↔ p = .nationaleOmbudsman) ∧
    (({ orgaan := .decentraal .waterschap, instantie := w.volgensAwb } : Gedraging).onderDeWet = true ↔ w = .nationaleOmbudsman) ∧
    ({ orgaan := .decentraal (.gemeenschappelijkeRegeling h), instantie := WetGemeenschappelijkeRegelingen.ombudsmanVan aangewezen } : Gedraging).onderDeWet = !aangewezen := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases g <;> decide
  · cases p <;> decide
  · cases w <;> decide
  · cases aangewezen <;> simp [Gedraging.onderDeWet, Gedraging.onderdelen, Orgaan.isDecentraal, WetGemeenschappelijkeRegelingen.ombudsmanVan]

/-- **De plicht om een klacht te onderzoeken is overal dezelfde (art. 9:18 Awb); alleen wie haar heeft, hangt van de gemeenteraad af.** Koos de raad een eigen instantie, dan is de Nationale ombudsman onbevoegd. -/
theorem gemeente_zelfdePlicht (k : Gemeentewet.Klachtinstantie) (f : Awb.Onbevoegdheidsfeiten) (gr : List Awb.GeenPlicht) (t : Awb.Verzoektermijn) (i : Dag) :
    onderzoeksplicht { orgaan := .decentraal .gemeente, instantie := k.volgensAwb } f gr t i none = if k = .nationaleOmbudsman then Awb.onderzoeksplicht f gr t i else .onbevoegd := by
  have h (o : Awb.Ombudsman) : ({ orgaan := .decentraal .gemeente, instantie := o } : Gedraging).onderDeWet = (o == .nationaal) := by cases o <;> decide
  simp only [onderzoeksplicht, h]
  cases k <;> simp [Gemeentewet.Klachtinstantie.volgensAwb]
  cases Awb.onderzoeksplicht f gr t i <;> rfl

/-- **Een klacht van oudejaarsdag blijft bij de Nationale ombudsman, een klacht van nieuwjaarsdag gaat naar de gemeentelijke.** Een geldig besluit (art. 81p lid 2 Gemeentewet) werkt alleen per 1 januari. -/
theorem wisseling_perJanuari (b : Gemeentewet.Ombudsmanbesluit) (h : b.geldig = true) (nu : Dag) (hn : b.per.nr ≤ nu) :
    b.per.maand = 1 ∧ b.per.dag = 1 ∧ (∀ d, d < b.per.nr → behandelaar { ingang := b.per.nr } (some d) nu = .nationaal) ∧
      behandelaar { ingang := b.per.nr } (some b.per.nr) nu = .decentraal := by
  simp only [Gemeentewet.Ombudsmanbesluit.geldig, Bool.and_eq_true, beq_iff_eq] at h
  have hg : ({ ingang := b.per.nr } : Voorziening).geldtOp nu = true := by simp [Voorziening.geldtOp, hn]
  exact ⟨h.1.1, h.1.2, (wisseling_lopendeKlacht _ nu hg).1, (wisseling_lopendeKlacht _ nu hg).2.1⟩

/-! ## Onverenigbare ambten -/

/-- Als welke betrekking de Gemeentewet, de Provinciewet en de Waterschapswet deze ambtsdrager noemen. -/
@[artikel "9" 1]
def Ambtsdrager.volgensGemeentewet : Ambtsdrager → Gemeentewet.Betrekking
  | .ombudsman => .nationaleOmbudsman
  | .substituut _ => .substituutOmbudsman

@[inherit_doc Ambtsdrager.volgensGemeentewet, artikel "9" 1]
def Ambtsdrager.volgensProvinciewet : Ambtsdrager → Provinciewet.Betrekking
  | .ombudsman => .nationaleOmbudsman
  | .substituut _ => .substituutOmbudsman

@[inherit_doc Ambtsdrager.volgensGemeentewet, artikel "9" 1]
def Ambtsdrager.volgensWaterschapswet : Ambtsdrager → Waterschapswet.Betrekking
  | .ombudsman => .nationaleOmbudsman
  | .substituut _ => .substituutOmbudsman

/-- **Een (Kinder)ombudsman kan geen enkel ambt in gemeente, provincie of waterschap hebben**, ook niet in een rekenkamer. De drie wetten verbieden het elk zelf. -/
theorem ombudsman_nergensBestuurder (a : Ambtsdrager) (g : Gemeentewet.Ambt) (p : Provinciewet.Ambt) (w : Waterschapswet.Ambt) :
    Gemeentewet.onverenigbaar g a.volgensGemeentewet = true ∧ Provinciewet.onderdeel p a.volgensProvinciewet = some (if a = .ombudsman then 'e' else 'f') ∧
      Provinciewet.onverenigbaar p a.volgensProvinciewet = true ∧ Waterschapswet.onderdeel w a.volgensWaterschapswet = some (if a = .ombudsman then 'e' else 'f') ∧
        Waterschapswet.onverenigbaar w a.volgensWaterschapswet = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rcases a with _ | (_ | _ | _) <;> cases g <;> decide
  · rcases a with _ | (_ | _ | _) <;> cases p <;> decide
  · rcases a with _ | (_ | _ | _) <;> cases p <;> decide
  · rcases a with _ | (_ | _ | _) <;> cases w <;> decide
  · rcases a with _ | (_ | _ | _) <;> cases w <;> decide

/-- Hoe art. 5 het raadslidmaatschap en een betaald bestuursambt in de gemeente noemt. Voor het rekenkamerlid hangt het af van een vaste beloning. -/
@[artikel "5" 1]
def betrekkingVan (vasteBeloning : Bool) : Gemeentewet.Ambt → Betrekking
  | .raadslid => .gekozenLid
  | .wethouder | .burgemeester => .openbareBetrekking true
  | .rekenkamerlid => .openbareBetrekking vasteBeloning

/-- **Het verbod staat aan twee kanten, op één plek na.** Een lid van een gemeentelijke rekenkamer zonder vaste beloning is voor art. 5 lid 1 niet onverenigbaar; alleen de Gemeentewet verbiedt het. Omdat art. 3 alleen kijkt
naar wat "bij deze wet" onverenigbaar is, raakt de ombudsman daardoor zijn ambt niet vanzelf kwijt. -/
theorem verbod_tweeKanten (g : Gemeentewet.Ambt) (v : Bool) : Gemeentewet.onverenigbaar g .nationaleOmbudsman = true ∧
    ((Ontslaggrond.aanvaarding (betrekkingVan v g)).gaatOp = false ↔ g = .rekenkamerlid ∧ v = false) := by cases g <;> cases v <;> decide

/-! ## Ontslag: landelijk en lokaal vergeleken -/

/-- De grond van art. 3 die hoort bij een reden uit art. 81q Gemeentewet, dezelfde als in art. 79r Provinciewet en 51c Waterschapswet. `verboden`: de aanvaarde betrekking staat in art. 5 lid 1; anders is zij alleen ongewenst. -/
@[artikel "3" 2]
def grondVan (verboden : Bool) : Gemeentewet.Ontslagreden → Option Ontslaggrond
  | .eigenVerzoek => some .eigenVerzoek
  | .onverenigbareFunctie => some (.aanvaarding (if verboden then .advocaat else .andere))
  | .misdrijf => some .misdrijf
  | .insolventie | .schuldsanering => some .insolventie
  | .vertrouwenGeschaad => some .vertrouwenGeschaad
  | .blijvendOngeschikt => some .blijvendOngeschikt
  | .verbodenHandeling => none

/-- **Een gemeentelijke ombudsman verliest zijn ambt door een ongewenste bijbaan, de Nationale ombudsman niet.** Verder zijn de redenen dezelfde. -/
theorem ontslag_lokaalStrenger (r : Gemeentewet.Ontslagreden) (v : Bool) :
    ((r.ombudsman = .moet ↔ (grondVan v r).any (·.gaatOp) = true) ↔ ¬(r = .onverenigbareFunctie ∧ v = false)) ∧
      Provinciewet.ontslagOmbudsman r = r.ombudsman ∧ Waterschapswet.ontslagOmbudsman r = r.ombudsman := by cases r <;> cases v <;> decide

/-- **De gemeentelijke ombudsman mag honderd worden, en hoeft geen Nederlander te blijven.** Alleen de Nationale ombudsman moet weg op zijn zeventigste of bij het verlies van zijn Nederlanderschap; geen reden uit de Gemeentewet
komt daarmee overeen. -/
theorem ontslag_alleenLandelijk (g : Ontslaggrond) (h : g.gaatOp = true) (hb : ∀ b, g ≠ .aanvaarding b) :
    (∀ r v, grondVan v r ≠ some g) ↔ g = .leeftijd ∨ g = .verliesNederlanderschap := by
  constructor
  · intro hr
    cases g with
    | leeftijd => exact .inl rfl
    | verliesNederlanderschap => exact .inr rfl
    | aanvaarding b => exact absurd rfl (hb b)
    | eigenVerzoek => exact absurd rfl (hr .eigenVerzoek true)
    | blijvendOngeschikt => exact absurd rfl (hr .blijvendOngeschikt true)
    | misdrijf => exact absurd rfl (hr .misdrijf true)
    | insolventie => exact absurd rfl (hr .insolventie true)
    | vertrouwenGeschaad => exact absurd rfl (hr .vertrouwenGeschaad true)
  · rintro (rfl | rfl) r v <;> cases r <;> cases v <;> decide

/-- **Tegen de Nationale ombudsman kan de Kamer al bij een vervolging optreden; een gemeenteraad moet wachten op voorarrest of een vonnis.** -/
theorem nonactief_landelijkEerder : Nonactiviteitsgrond.vervolging.regel = .kan ∧ Gemeentewet.Nonactiviteitsreden.gerechtelijkOnderzoek.ombudsman = .geenReden ∧
    Gemeentewet.Nonactiviteitsreden.voorlopigeHechtenis.ombudsman = Nonactiviteitsgrond.voorlopigeHechtenis.regel ∧ Gemeentewet.Nonactiviteitsreden.misdrijf.ombudsman = Nonactiviteitsgrond.misdrijf.regel ∧
      Gemeentewet.Nonactiviteitsreden.insolventie.ombudsman = Nonactiviteitsgrond.insolventie.regel := by decide

end Wetgeving.WetNationaleOmbudsman
