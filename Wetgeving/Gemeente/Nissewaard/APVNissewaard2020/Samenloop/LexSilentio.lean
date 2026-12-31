import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.AlcoholEnKansspelen
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Burgemeester
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Dieren
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Evenementen
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.HelingEnCarbid
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Nachtverblijf
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.OpenbareInrichtingen
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Sluitingsbevelen
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Sluitingstijden
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H3.Vergunning
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H5.Collecteren
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H5.Parkeren
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H5.Snuffelmarkten
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H5.Standplaatsen
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H5.Venten
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H5.VuurEnAs

/-!
# APV Nissewaard: bij welke aanvraag telt stilzitten als ja?

Beslist de gemeente niet op tijd, dan is er soms een vergunning van rechtswege (Awb § 4.1.3.3). Zegt een APV-artikel daar iets
over, dan beslist dat artikel. Zwijgt het, dan beslist art. 28 Dienstenwet. Art. 2:10 lid 8 staat hier niet bij: dat maakt
onderscheid naar omgevingsvergunningen.
-/

namespace Wetgeving.APVNissewaard2020.Samenloop

open Wetgeving

/-- **Bij deze twaalf artikelen is stilzitten nooit een ja**, ook niet voor een dienst: evenementen (2:25), horeca (2:28, 2:29),
kamerverhuur (2:37b), bedrijven (2:38a), speelgelegenheden (2:39), carbid (2:73a), gebiedsontzeggingen (2:78), seksbedrijven (3:3),
autobedrijven (5:2, 5:3) en collectes (5:13). -/
theorem lexSilentio_uitgesloten (a : Dienstenrichtlijn.Activiteit) (b : Dienstenwet.Besluitsoort) (eu : Bool) :
    (∀ r ∈ [H2.art2_25_lid9_lexSilentioPositivo, H2.art2_28_lid4_lexSilentioPositivo, H2.art2_29_lid10_lexSilentioPositivo,
        H2.art2_37b_lid5_lexSilentioPositivo, H2.art2_38a_lid14_lexSilentioPositivo, H2.art2_39_lid4_lexSilentioPositivo,
        H2.art2_73a_lid4_lexSilentioPositivo, H2.art2_78_lid6_lexSilentioPositivo, H3.art3_3_lid4_lexSilentioPositivo],
      H1.LexSilentio.geldt ⟨r, a, b, eu⟩ = false) ∧
    ∀ f ∈ [H5.art5_2_lid5_fictie, H5.art5_3_lid3_fictie, H5.art5_13_lid5_fictie],
      H1.LexSilentio.geldt { f with activiteit := a, besluit := b, uitvoeringEuVerordening := eu } = false := by
  constructor <;> intro x hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  · rcases hx with h | h | h | h | h | h | h | h | h <;> subst h <;> rfl
  · rcases hx with h | h | h <;> subst h <;> rfl

/-- **Bij deze zes artikelen telt stilzitten altijd als ja**, ook als het geen dienst is: bijen (2:64), het verkoopregister (2:67),
kampeermiddelen (5:6), reclamevoertuigen (5:7), grote voertuigen (5:8) en verstrooiing van as (5:36). -/
theorem lexSilentio_toegestaan (a : Dienstenrichtlijn.Activiteit) (b : Dienstenwet.Besluitsoort) (eu : Bool) :
    (∀ r ∈ [H2.art2_64_lid6_lexSilentioPositivo, H2.art2_67_lid3_lexSilentioPositivo],
      H1.LexSilentio.geldt ⟨r, a, b, eu⟩ = true) ∧
    ∀ f ∈ [H5.art5_6_lid4_fictie, H5.art5_7_lid3_fictie, H5.art5_8_lid5_fictie, H5.art5_36_lid4_fictie],
      H1.LexSilentio.geldt { f with activiteit := a, besluit := b, uitvoeringEuVerordening := eu } = true := by
  constructor <;> intro x hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  · rcases hx with h | h <;> subst h <;> rfl
  · rcases hx with h | h | h | h <;> subst h <;> rfl

/-- **Bij venten, een standplaats en een snuffelmarkt zwijgt de APV en beslist de Dienstenwet**: alleen de vergunning voor een dienst
komt er vanzelf (5:15, 5:18 en 5:23 met art. 28 Dienstenwet). -/
theorem lexSilentio_dienstenwetBeslist (a : Dienstenrichtlijn.Activiteit) :
    ∀ f ∈ [H5.art5_15_fictie a, H5.art5_18_fictie a, H5.art5_23_fictie a],
      f.geldt = Dienstenwet.art2_dienstenvergunning a .toegangTotOfUitoefeningVanDienst := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with h | h | h <;> subst h <;> exact Bool.and_true _

end Wetgeving.APVNissewaard2020.Samenloop
