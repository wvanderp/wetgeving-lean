import ApvNissewaard.H2.Lokaal

namespace Apv.H2

/-- De acht begrippen van APV 2:34a verwijzen elk naar de Alcoholwet. -/
inductive art2_34a_Begrip where
  | alcoholhoudendeDrank | horecabedrijf | horecalokaliteit | inrichting
  | paracommercieleRechtspersoon | sterkeDrank | slijtersbedrijf | zwakAlcoholhoudendeDrank

/-- APV 2:34a: de betekenis wordt geleverd door de externe bron. -/
def art2_34a_betekenis {α : Type} (alcoholwet : art2_34a_Begrip → α → Prop)
    (begrip : art2_34a_Begrip) : α → Prop :=
  alcoholwet begrip

/-- Categorieën in APV 2:34b leden 1, 3 en 4. -/
inductive Art2_34b_Soort where
  | sportief | socialeInteractie | overige

/-- APV 2:34b leden 1–4: schenktijden in doorlopende minuten.
De grenzen van reguliere en statutaire activiteiten horen bij dezelfde situatie als de verstrekking. -/
def art2_34b_schenktijd (soort : Art2_34b_Soort) (tijd middag middernacht : Tijdstip)
    (verenigingsOfWedstrijdEinde : Option Tijdstip)
    (statutaireActiviteit : Option (Tijdstip × Tijdstip)) : Prop :=
  match soort with
  | .sportief =>
    (middag ≤ tijd ∧ tijd ≤ middernacht) ∨
      ∃ eind, verenigingsOfWedstrijdEinde = some eind ∧ middernacht ≤ eind + 60 ∧
        middernacht < tijd ∧ tijd ≤ eind + 60
  | .socialeInteractie => middag ≤ tijd ∧ tijd ≤ middernacht
  | .overige =>
    ∃ begin eind, statutaireActiviteit = some (begin, eind) ∧ begin ≤ eind ∧
      begin ≤ tijd + 60 ∧ tijd ≤ eind + 60

/-- APV 2:34b lid 6: gekozen lezing met een afzonderlijk jaarmaximum per soort bijeenkomst,
inclusief de bijeenkomst die wordt beoordeeld. Een overlappende bijeenkomst telt voor beide. -/
def art2_34b_lid6_binnenMaximum (persoonlijk externPubliek : Prop)
    (persoonlijkTotaal externTotaal : Nat) : Prop :=
  (persoonlijk → persoonlijkTotaal ≤ 10) ∧ (externPubliek → externTotaal ≤ 10)

/-- APV 2:34b leden 5–7: het verbod wegens oneerlijke mededinging en de afzonderlijke
meldplicht voor een bijzondere bijeenkomst. -/
def art2_34b_lid5_verboden (persoonlijk externPubliek oneerlijkeMededinging
    binnenUitzonderingLid6 : Prop) : Prop :=
  overtreding ((persoonlijk ∨ externPubliek) ∧ oneerlijkeMededinging) binnenUitzonderingLid6

/-- APV 2:34b lid 7: het aantal werkdagen kijkt terug vanaf de bijeenkomst. -/
def art2_34b_lid7_tijdig (meldingAanBurgemeesterWerkdagen : Option Nat) : Prop :=
  ∃ n, meldingAanBurgemeesterWerkdagen = some n ∧ 10 ≤ n

/-- APV 2:34c: grondslag voor voorschriften en een beperking tot zwak-alcoholhoudende drank. -/
def art2_34c_kanBeperken (vergunningAlcoholwet3 orde veiligheid zedelijkheid volksgezondheid : Prop) :
    Prop :=
  vergunningAlcoholwet3 ∧ (orde ∨ veiligheid ∨ zedelijkheid ∨ volksgezondheid)

/-- APV 2:38a (tweede voorkomen, afdeling 7) lid 1: definitie speelgelegenheid. -/
def art2_38a_2_lid1_speelgelegenheid (publiekToegankelijk bedrijfsmatig spel
    geldOfInwisselbaarTeWinnenOfVerliezen : Prop) : Prop :=
  publiekToegankelijk ∧ bedrijfsmatig ∧ spel ∧ geldOfInwisselbaarTeWinnenOfVerliezen

/-- APV 2:38a (afdeling 7) lid 2: begrippen met een definitie in de Wok behouden die betekenis. -/
def art2_38a_2_lid2_betekenis {α : Type} (wokBegrip : α → Prop) : α → Prop := wokBegrip

/-- APV 2:39 leden 1 en 2: vergunningplicht en afbakening. -/
def art2_39_verboden (exploitatieSpeelgelegenheid vergunning wokVoorziet speelautomatenhalVoorziet :
    Prop) : Prop :=
  overtreding exploitatieSpeelgelegenheid (vergunning ∨ wokVoorziet ∨ speelautomatenhalVoorziet)

/-- APV 2:39 lid 3: verplichte weigering, naast de algemene weigeringsgronden. -/
def art2_39_lid3_moetWeigeren (ontoelaatbareInvloedWoonLeefOfOrde strijdOmgevingsplan : Prop) : Prop :=
  ontoelaatbareInvloedWoonLeefOfOrde ∨ strijdOmgevingsplan

/-- APV 2:39 lid 4: geen positieve fictieve beschikking. -/
def art2_39_lid4_lexSilentioPositivo : Bool := false

/-- APV 2:40: maxima voor de twee soorten inrichtingen volgens de Wok. -/
def art2_40_toegestaan (hoogdrempelig : Bool) (aantal : Nat) : Prop :=
  aantal ≤ if hoogdrempelig then 2 else 0

end Apv.H2
